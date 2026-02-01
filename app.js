// 双簧管音准分析器 V0.1
// WebAudio + autocorrelation pitch + 事件切分 + 三套统计（Overall 为主分数）
// 新增：输入类型（双簧管/人声） + 实时输入电平与波形显示

const UI = {
  inputProfile: document.getElementById("inputProfile"),
  aRef: document.getElementById("aRef"),
  temperament: document.getElementById("temperament"),
  key: document.getElementById("key"),
  centsTol: document.getElementById("centsTol"),
  longMs: document.getElementById("longMs"),
  wShort: document.getElementById("wShort"),

  btnStart: document.getElementById("btnStart"),
  btnStop: document.getElementById("btnStop"),

  liveNote: document.getElementById("liveNote"),
  liveHz: document.getElementById("liveHz"),
  liveCents: document.getElementById("liveCents"),
  liveClass: document.getElementById("liveClass"),

  countAll: document.getElementById("countAll"),
  countLong: document.getElementById("countLong"),
  countShort: document.getElementById("countShort"),

  kpiOverall: document.getElementById("kpiOverall"),
  kpiOverallSub: document.getElementById("kpiOverallSub"),
  kpiLong: document.getElementById("kpiLong"),
  kpiLongSub: document.getElementById("kpiLongSub"),
  kpiShort: document.getElementById("kpiShort"),
  kpiShortSub: document.getElementById("kpiShortSub"),

  eventsTbody: document.querySelector("#eventsTable tbody"),
  reportMeta: document.getElementById("reportMeta"),

  meterFill: document.getElementById("meterFill"),
  meterText: document.getElementById("meterText"),
  scope: document.getElementById("scope"),
};

const CFG = {
  hopMs: 10,
  windowMs: 40,
  minEventMs: 30,
  sameNoteCentsBand: 50, // 事件切分中“同一音”的容许漂移
};

let audioCtx = null;
let analyser = null;
let micStream = null;
let rafId = null;

let isRunning = false;
let startPerf = 0;

// frame buffer
let buf = null;
let sampleRate = 48000;

// 事件状态
let curEvent = null; // {startMs, lastMs, noteName, midiRounded, centsArr, hzArr, confArr, lastCents, fTarget}
let events = [];     // finalized events

function nowMs() {
  return performance.now() - startPerf;
}

// Profile tuning: keep OBOE strict by default; VOICE is looser and uses larger fftSize.
function getProfileTuning(params) {
  if (params.inputProfile === "oboe") {
    return {
      label: "OBOE",
      fftSize: 2048,
      rmsMin: 0.01,
      corrMin: 0.15,
      confMin: 0.6,
      fMinHz: 70,
      fMaxHz: 1200,
    };
  }
  return {
    label: "VOICE",
    fftSize: 4096,
    rmsMin: 0.003,
    corrMin: 0.06,
    confMin: 0.35,
    fMinHz: 50,
    fMaxHz: 1200,
  };
}

// ---------------- Pitch detection (autocorrelation) ----------------
// Returns {freqHz, confidence, rms} or null
function autoCorrelate(buffer, sampleRate, tuning) {
  const SIZE = buffer.length;

  // Compute RMS to reject silence
  let rms = 0;
  for (let i = 0; i < SIZE; i++) {
    const v = buffer[i];
    rms += v * v;
  }
  rms = Math.sqrt(rms / SIZE);
  if (rms < tuning.rmsMin) return null;

  // Autocorrelation
  const MAX_SAMPLES = Math.floor(SIZE / 2);
  let bestOffset = -1;
  let bestCorr = 0;

  const MIN_OFFSET = Math.floor(sampleRate / tuning.fMaxHz);
  const MAX_OFFSET = Math.floor(sampleRate / tuning.fMinHz);
  const upper = Math.min(MAX_SAMPLES, MAX_OFFSET);

  for (let offset = MIN_OFFSET; offset < upper; offset++) {
    let corr = 0;
    for (let i = 0; i < upper; i++) {
      corr += buffer[i] * buffer[i + offset];
    }
    corr = corr / upper;
    if (corr > bestCorr) {
      bestCorr = corr;
      bestOffset = offset;
    }
  }

  if (bestOffset === -1 || bestCorr < tuning.corrMin) return null;

  const freq = sampleRate / bestOffset;
  const confidence = Math.min(1, Math.max(0, (bestCorr - tuning.corrMin) / 0.30));
  return { freqHz: freq, confidence, rms };
}

// ---------------- Music utilities ----------------
const NOTE_NAMES = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"];

function freqToMidi(f) {
  // MIDI note where A4=440 is 69
  return 69 + 12 * Math.log2(f / 440);
}

function midiToFreqEqual(midi, a4) {
  // 12TET anchored at A4=a4
  return a4 * Math.pow(2, (midi - 69) / 12);
}

function midiToName(midi) {
  const m = Math.round(midi);
  const name = NOTE_NAMES[(m + 1200) % 12];
  const octave = Math.floor(m / 12) - 1;
  return { name, octave, midiRounded: m };
}

function centsOff(fMeas, fTarget) {
  return 1200 * Math.log2(fMeas / fTarget);
}

// ---- Just Intonation for D major, anchored on A4 ----
// Ratios relative to D: D=1/1, E=9/8, F#=5/4, G=4/3, A=3/2, B=5/3, C#=15/8
const D_MAJOR_RATIOS = {
  "D": 1/1,
  "E": 9/8,
  "F#": 5/4,
  "G": 4/3,
  "A": 3/2,
  "B": 5/3,
  "C#": 15/8,
};

function targetFreqJustA(noteName, fMeas, a4) {
  const D4 = a4 * 2/3;

  if (!(noteName in D_MAJOR_RATIOS)) return null;

  let base = D4 * D_MAJOR_RATIOS[noteName];

  // Align by octaves to be closest to measured frequency.
  if (!isFinite(fMeas) || fMeas <= 0) return base;

  const k = Math.round(Math.log2(fMeas / base));
  return base * Math.pow(2, k);
}

// ---------------- Event segmentation ----------------
function finalizeEvent(ev, params) {
  const dur = ev.lastMs - ev.startMs;
  if (dur < CFG.minEventMs) return null;

  const isLong = dur >= params.longMs;
  const category = isLong ? "long" : "short";

  // long: trim head/tail min(50ms, 20%)
  let startIdx = 0;
  let endIdx = ev.centsArr.length; // exclusive

  if (isLong && ev.centsArr.length > 10) {
    const trimMs = Math.min(50, dur * 0.2);
    const trimFrames = Math.floor(trimMs / CFG.hopMs);
    startIdx = Math.min(trimFrames, ev.centsArr.length - 1);
    endIdx = Math.max(startIdx + 1, ev.centsArr.length - trimFrames);
  }

  const centsSlice = ev.centsArr.slice(startIdx, endIdx);
  const hzSlice = ev.hzArr.slice(startIdx, endIdx);
  const confSlice = ev.confArr.slice(startIdx, endIdx);

  const centsMed = median(centsSlice);
  const hzMed = median(hzSlice);
  const confMean = mean(confSlice);

  const fTarget = ev.fTarget; // stored last computed target near octave

  const pass = Math.abs(centsMed) <= params.centsTol;

  return {
    startMs: Math.round(ev.startMs),
    endMs: Math.round(ev.lastMs),
    durMs: Math.round(dur),
    noteName: ev.noteName,
    midiRounded: ev.midiRounded,
    hzMeas: hzMed,
    hzTarget: fTarget,
    cents: centsMed,
    confidence: confMean,
    category,
    pass,
  };
}

function median(arr) {
  if (!arr.length) return NaN;
  const a = [...arr].sort((x,y)=>x-y);
  const mid = Math.floor(a.length/2);
  return a.length % 2 ? a[mid] : (a[mid-1]+a[mid])/2;
}
function mean(arr) {
  if (!arr.length) return NaN;
  let s=0; for (const v of arr) s+=v;
  return s/arr.length;
}

// ---------------- Input meter + scope ----------------
function drawScopeAndMeter(timeBuf, tuning, pitch) {
  // dBFS from RMS
  let rms = 0;
  for (let i = 0; i < timeBuf.length; i++) rms += timeBuf[i] * timeBuf[i];
  rms = Math.sqrt(rms / timeBuf.length);

  const db = 20 * Math.log10(rms + 1e-9);
  const pct = Math.max(0, Math.min(100, (db + 60) / 60 * 100));
  UI.meterFill.style.width = `${pct.toFixed(1)}%`;
  UI.meterText.textContent = isFinite(db) ? `${db.toFixed(1)} dBFS` : "— dBFS";

  const c = UI.scope;
  if (!c) return;
  const ctx = c.getContext("2d");
  const w = c.width, h = c.height;

  ctx.clearRect(0, 0, w, h);

  // mid line
  ctx.globalAlpha = 0.35;
  ctx.beginPath();
  ctx.moveTo(0, h/2);
  ctx.lineTo(w, h/2);
  ctx.strokeStyle = "#6aa8ff";
  ctx.stroke();
  ctx.globalAlpha = 1;

  // waveform
  ctx.beginPath();
  const step = Math.max(1, Math.floor(timeBuf.length / w));
  for (let x = 0; x < w; x++) {
    const i = x * step;
    const y = (0.5 - timeBuf[i] / 2) * h;
    if (x === 0) ctx.moveTo(x, y);
    else ctx.lineTo(x, y);
  }
  ctx.strokeStyle = "#eaeef7";
  ctx.stroke();

  // label
  ctx.font = "12px ui-sans-serif, system-ui";
  ctx.fillStyle = "#9aa3b2";
  const p = pitch ? `${pitch.freqHz.toFixed(1)}Hz` : "—";
  ctx.fillText(`${tuning.label} · ${p}`, 10, 18);
}

// ---------------- Main loop ----------------
async function start() {
  if (isRunning) return;

  events = [];
  curEvent = null;

  UI.eventsTbody.innerHTML = "";
  UI.kpiOverall.textContent = "—";
  UI.kpiLong.textContent = "—";
  UI.kpiShort.textContent = "—";
  UI.reportMeta.textContent = "";

  const params = readParams();
  const tuning = getProfileTuning(params);

  audioCtx = new (window.AudioContext || window.webkitAudioContext)();
  sampleRate = audioCtx.sampleRate;

  micStream = await navigator.mediaDevices.getUserMedia({
    audio: {
      echoCancellation: false,
      noiseSuppression: false,
      autoGainControl: false,
    }
  });

  const src = audioCtx.createMediaStreamSource(micStream);

  analyser = audioCtx.createAnalyser();
  analyser.fftSize = tuning.fftSize; // profile-specific
  analyser.smoothingTimeConstant = 0;

  src.connect(analyser);

  buf = new Float32Array(analyser.fftSize);

  isRunning = true;
  UI.btnStart.disabled = true;
  UI.btnStop.disabled = false;

  startPerf = performance.now();
  UI.liveClass.textContent = "录制中…";

  const loop = () => {
    if (!isRunning) return;

    analyser.getFloatTimeDomainData(buf);

    const paramsNow = readParams();           // allow live switching (optional)
    const tuningNow = getProfileTuning(paramsNow);

    const pitch = autoCorrelate(buf, sampleRate, tuningNow);
    drawScopeAndMeter(buf, tuningNow, pitch);

    const tMs = nowMs();

    if (!pitch) {
      handleNoPitch(tMs, paramsNow);
      renderLive(null);
      rafId = requestAnimationFrame(loop);
      return;
    }

    const f = pitch.freqHz;
    const conf = pitch.confidence;

    if (conf < tuningNow.confMin) {
      handleNoPitch(tMs, paramsNow);
      renderLive(null);
      rafId = requestAnimationFrame(loop);
      return;
    }

    const midi = freqToMidi(f);
    const { name, octave, midiRounded } = midiToName(midi);

    // compute target freq based on temperament
    const a4 = paramsNow.aRef;
    let fTarget = null;

    if (paramsNow.temperament === "equal") {
      fTarget = midiToFreqEqual(midiRounded, a4);
    } else {
      fTarget = targetFreqJustA(name, f, a4);
      if (fTarget == null) {
        // outside D major pitch class -> still show but score against equal for now
        fTarget = midiToFreqEqual(midiRounded, a4);
      }
    }

    const cents = centsOff(f, fTarget);

    const noteName = name; // pitch class only

    // Event segmentation: same note if noteName same and cents not jumping too far
    if (!curEvent) {
      curEvent = newEvent(tMs, noteName, midiRounded, fTarget);
    } else {
      const sameName = curEvent.noteName === noteName;
      const centsDriftOk = Math.abs(cents - curEvent.lastCents) <= CFG.sameNoteCentsBand;

      if (!(sameName && centsDriftOk)) {
        const fin = finalizeEvent(curEvent, paramsNow);
        if (fin) events.push(fin);
        curEvent = newEvent(tMs, noteName, midiRounded, fTarget);
      }
    }

    // push samples
    curEvent.lastMs = tMs;
    curEvent.lastCents = cents;
    curEvent.hzArr.push(f);
    curEvent.centsArr.push(cents);
    curEvent.confArr.push(conf);
    curEvent.fTarget = fTarget;

    renderLive({ noteName, octave, hz: f, cents, fTarget, conf, tMs }, paramsNow);
    updateCounters(paramsNow);

    rafId = requestAnimationFrame(loop);
  };

  rafId = requestAnimationFrame(loop);
}

function newEvent(tMs, noteName, midiRounded, fTarget) {
  return {
    startMs: tMs,
    lastMs: tMs,
    noteName,
    midiRounded,
    fTarget,
    lastCents: 0,
    hzArr: [],
    centsArr: [],
    confArr: [],
  };
}

function handleNoPitch(tMs, params) {
  if (!curEvent) return;
  const gap = tMs - curEvent.lastMs;
  if (gap >= 30) {
    const fin = finalizeEvent(curEvent, params);
    if (fin) events.push(fin);
    curEvent = null;
    updateCounters(params);
  }
}

function stop() {
  if (!isRunning) return;

  const params = readParams();

  isRunning = false;
  UI.btnStart.disabled = false;
  UI.btnStop.disabled = true;

  if (rafId) cancelAnimationFrame(rafId);
  rafId = null;

  // finalize current event
  if (curEvent) {
    const fin = finalizeEvent(curEvent, params);
    if (fin) events.push(fin);
    curEvent = null;
  }

  // close audio
  if (micStream) {
    micStream.getTracks().forEach(t => t.stop());
    micStream = null;
  }
  if (audioCtx) {
    audioCtx.close();
    audioCtx = null;
  }

  UI.liveClass.textContent = "已结束";
  renderLive(null);

  renderReport(params);
}

function readParams() {
  return {
    inputProfile: UI.inputProfile.value, // oboe | voice
    aRef: Number(UI.aRef.value),
    temperament: UI.temperament.value, // equal | justA
    key: UI.key.value, // D
    centsTol: Number(UI.centsTol.value),
    longMs: Number(UI.longMs.value),
    wShort: Number(UI.wShort.value),
  };
}

// ---------------- Rendering ----------------
function renderLive(info, params) {
  if (!info) {
    UI.liveNote.textContent = "—";
    UI.liveHz.textContent = "—";
    UI.liveCents.textContent = "—";
    return;
  }
  UI.liveNote.textContent = info.noteName + info.octave;
  UI.liveHz.textContent = `${info.hz.toFixed(1)} Hz`;
  const c = info.cents;
  const sign = c >= 0 ? "+" : "";
  UI.liveCents.textContent = `${sign}${c.toFixed(1)} c`;
}

function updateCounters(params) {
  let longCount = 0, shortCount = 0;
  for (const e of events) {
    if (e.category === "long") longCount++;
    else if (e.category === "short") shortCount++;
  }

  UI.countAll.textContent = String(events.length);
  UI.countLong.textContent = String(longCount);
  UI.countShort.textContent = String(shortCount);

  UI.kpiOverallSub.textContent =
    `w_long=1.0 · w_short=${params.wShort.toFixed(2)} · 阈值±${params.centsTol}c · 长音≥${params.longMs}ms`;
}

function renderReport(params) {
  const longs = events.filter(e => e.category === "long");
  const shorts = events.filter(e => e.category === "short");

  const longTotal = longs.length;
  const shortTotal = shorts.length;
  const longPass = longs.filter(e => e.pass).length;
  const shortPass = shorts.filter(e => e.pass).length;

  const wLong = 1.0;
  const wShort = params.wShort;

  const denom = (wLong*longTotal + wShort*shortTotal);
  const overall = denom > 0 ? (wLong*longPass + wShort*shortPass) / denom : NaN;

  UI.kpiOverall.textContent = isFinite(overall) ? `${(overall*100).toFixed(1)}%` : "—";
  UI.kpiLong.textContent = longTotal ? `${(longPass/longTotal*100).toFixed(1)}%` : "—";
  UI.kpiShort.textContent = shortTotal ? `${(shortPass/shortTotal*100).toFixed(1)}%` : "—";

  UI.kpiLongSub.textContent = longTotal ? `${longPass}/${longTotal}（长音）` : "无长音事件";
  UI.kpiShortSub.textContent = shortTotal ? `${shortPass}/${shortTotal}（短音）` : "无短音事件";

  UI.eventsTbody.innerHTML = "";
  events.forEach((e, idx) => {
    const tr = document.createElement("tr");

    const passCls = e.pass ? "good" : "bad";
    const passText = e.pass ? "✅" : "❌";

    tr.innerHTML = `
      <td>${idx+1}</td>
      <td>${e.startMs}–${e.endMs}</td>
      <td>${e.durMs}</td>
      <td>${e.noteName}</td>
      <td>${e.hzMeas.toFixed(1)}</td>
      <td>${e.hzTarget.toFixed(1)}</td>
      <td class="${passCls}">${e.cents >= 0 ? "+" : ""}${e.cents.toFixed(1)}</td>
      <td class="${passCls}">${passText}</td>
      <td>${e.category === "long" ? "Long" : "Short"}</td>
    `;
    UI.eventsTbody.appendChild(tr);
  });

  const meta = [
    `输入=${params.inputProfile === "voice" ? "人声" : "双簧管"}`,
    `A4=${params.aRef}Hz`,
    params.temperament === "equal" ? "平均律" : "纯律（锚点A，D大调）",
    `阈值±${params.centsTol}c`,
    `长音≥${params.longMs}ms`,
    `短音权重=${params.wShort.toFixed(2)}`,
    `事件数=${events.length}（长${longTotal}/短${shortTotal}）`,
  ];
  UI.reportMeta.textContent = "本次设置：" + meta.join(" · ");
}

// ---------------- UI wiring ----------------
UI.btnStart.addEventListener("click", async () => {
  try {
    await start();
  } catch (err) {
    console.error(err);
    alert("无法启动麦克风。请确认浏览器权限已允许麦克风，并使用 https 或 localhost 访问。");
    UI.btnStart.disabled = false;
    UI.btnStop.disabled = true;
  }
});
UI.btnStop.addEventListener("click", () => stop());
