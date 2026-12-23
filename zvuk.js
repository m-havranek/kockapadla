'use strict';
/* Kocka padla: zvuky. Všetko vyrába prehliadač (WebAudio), žiadne súbory.
   Prehliadač pustí zvuk až po prvom ťuknutí, preto sa kontext zakladá v Zvuk.wake(). */
const Zvuk = (() => {
  let ac = null, out = null, nb = null, on = localStorage.getItem('kpZvuk') !== '0', rat = 0;
  function wake() {
    if (!on) return;
    if (!ac) {
      const A = window.AudioContext || window.webkitAudioContext; if (!A) return;
      ac = new A(); const c = ac.createDynamicsCompressor(); out = ac.createGain(); out.gain.value = .55; out.connect(c); c.connect(ac.destination);
      nb = ac.createBuffer(1, ac.sampleRate * 2, ac.sampleRate); const d = nb.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    }
    if (ac.state === 'suspended') ac.resume().catch(() => {});
  }
  const ready = () => on && ac && ac.state === 'running';
  const env = (v, a, d, t = 0) => { const g = ac.createGain(), s = ac.currentTime + t; g.gain.setValueAtTime(.0001, s); g.gain.exponentialRampToValueAtTime(Math.max(.0002, v), s + a); g.gain.exponentialRampToValueAtTime(.0001, s + a + d); g.connect(out); return g; };
  function tone(f0, f1, v, a, d, type = 'sine', t = 0) { const o = ac.createOscillator(), s = ac.currentTime + t; o.type = type; o.frequency.setValueAtTime(f0, s); o.frequency.exponentialRampToValueAtTime(Math.max(1, f1), s + a + d); o.connect(env(v, a, d, t)); o.start(s); o.stop(s + a + d + .05); return o; }
  function noise(type, f0, f1, Q, v, a, d, t = 0) { const n = ac.createBufferSource(), f = ac.createBiquadFilter(), s = ac.currentTime + t; n.buffer = nb; n.loop = true; f.type = type; f.Q.value = Q; f.frequency.setValueAtTime(f0, s); f.frequency.exponentialRampToValueAtTime(Math.max(20, f1), s + a + d); n.connect(f); f.connect(env(v, a, d, t)); n.start(s, Math.random()); n.stop(s + a + d + .05); }
  function wood(k, v, t = 0) { [[610, .5, .055], [1130, .34, .038], [1910, .2, .024]].forEach(([f, g, d]) => tone(f * k, f * k * .97, g * v, .0012, d, 'sine', t)); noise('bandpass', 2600 * k, 1700 * k, 1.1, .34 * v, .001, .016, t); }
  const S = {
    // drevená kocka na drevenom stole: tri krátke dozvuky dreva a jemné cvaknutie, žiadny výbuch
    hit(v) { wood(.9 + Math.random() * .35, .16 + .5 * v); },
    slam(v) { wood(.72 + Math.random() * .1, .55 + .45 * v); tone(148, 92, .34 * v, .002, .11, 'sine'); if (v > .8) wood(1.3, .3, .035); },
    lift() { for (let i = 0; i < 4; i++) wood(1.5 + Math.random() * .5, .10 + Math.random() * .06, i * .062 + Math.random() * .015); },
    flip() { noise('highpass', 1800, 5200, .7, .2, .03, .09); noise('bandpass', 900, 400, 1, .3, .004, .05, .44); },
    tick() { tone(900, 700, .1, .002, .04, 'square'); },
    splat() { noise('lowpass', 1700, 180, 3, .9, .004, .17); tone(210, 50, .4, .004, .13); noise('bandpass', 500, 220, 4, .3, .02, .2, .08); },
    pop() { noise('highpass', 900, 3000, .7, .7, .002, .09); [0, .05, .09, .15, .2].forEach(t => tone(1500 + Math.random() * 1600, 1100, .07, .003, .12, 'sine', .05 + t)); },
    quack() { for (const t of [0, .15]) { const o = ac.createOscillator(), f = ac.createBiquadFilter(), s = ac.currentTime + t; o.type = 'sawtooth'; o.frequency.setValueAtTime(430, s); o.frequency.linearRampToValueAtTime(300, s + .1); f.type = 'bandpass'; f.frequency.setValueAtTime(1500, s); f.frequency.linearRampToValueAtTime(900, s + .1); f.Q.value = 5; o.connect(f); f.connect(env(.8, .01, .1, t)); o.start(s); o.stop(s + .16); } },
    zap() { noise('highpass', 5200, 900, .8, .8, .002, .3); tone(1700, 60, .3, .002, .22, 'sawtooth'); noise('lowpass', 380, 60, .8, .9, .03, 1.1, .07); },
    gold() { [523, 659, 784, 1047, 1319].forEach((f, i) => tone(f, f, .2, .01, .7, 'triangle', i * .075)); },
    // každý svet má svoj krátky príchod
    hlbka() { noise('lowpass', 1400, 160, 1.5, .8, .05, 1.5); tone(75, 62, .4, .3, 1.6); tone(230, 150, .1, .4, 1.3, 'sine', .3); for (let i = 0; i < 9; i++) tone(300 + Math.random() * 500, 900 + Math.random() * 700, .09, .01, .07, 'sine', .25 + i * .11 + Math.random() * .06); },
    iskra() { noise('lowpass', 320, 50, .8, 1, .04, 1.9); noise('highpass', 3800, 1200, .8, .3, .002, .16); tone(58, 40, .5, .02, 1.3, 'sawtooth'); },
    anonie() { tone(523, 523, .22, .004, .5, 'triangle'); tone(196, 196, .28, .004, .8, 'triangle', .24); },
    ulet() { tone(180, 1250, .2, .5, .6); tone(271, 1880, .11, .6, .6, 'triangle', .06); [0, .2, .4].forEach((t, i) => tone(1400 + i * 420, 1400 + i * 420, .06, .02, .8, 'sine', .7 + t)); },
    kto() { [[196, 0], [185, .3], [174, .6]].forEach(([f, t]) => tone(f, f * .99, .22, .02, .36, 'triangle', t)); tone(98, 92, .3, .05, 1.2, 'sine', .9); },
    prd() { [0, .17].forEach(s => { tone(190, 120, .3, .003, .07, 'sine', s); noise('lowpass', 900, 300, 1, .3, .002, .05, s); }); }, // ťuk-ťuk na mikrofón
    klub() { noise('lowpass', 700, 200, .8, .16, .08, .4); },
  };
  return {
    wake, get on() { return on; },
    toggle() { on = !on; localStorage.setItem('kpZvuk', on ? '1' : '0'); if (on) wake(); else { this.charge(0); if (ac) ac.suspend().catch(() => {}); } return on; },
    play(n, v = 1) { if (ready() && S[n]) try { S[n](v); } catch {} },
    // napínanie hodu: kocka hrká v dlani, čím dlhšie držíš, tým rýchlejšie
    charge(v) {
      if (!ready() || !(v > 0)) { rat = 0; return; }
      const n = ac.currentTime; if (n < rat) return;
      wood(1.35 + Math.random() * .7, .10 + .16 * v + Math.random() * .05); rat = n + (.15 - .095 * v) * (.75 + Math.random() * .5);
    },
  };
})();
