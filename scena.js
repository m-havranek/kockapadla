'use strict';
/* Kocka padla: 3D scéna (WebGL2, bez knižníc).
   Jedno plátno za celou stránkou. Stôl má polomer 1, doska je v y = 0, z smeruje k tebe.
   Kamera je pevná a premieta do rovnakých súradníc, aké má SVG stôl (šírka 390, začiatok y 222),
   takže menovky, ťukacie plochy a let karty rátajú s tými istými číslami.
   Svet (podmorie, búrka, vesmír…) sa mení vlnou, ktorá sa šíri od miesta, kam kocka dopadla.
   Keď WebGL2 nie je, Scena.init vráti false a hra ostane pri SVG stole. */
const Scena = (() => {
  const WID = {klub: 0, hlbka: 1, iskra: 2, anonie: 3, ulet: 4, kto: 5, prd: 6};
  const TH = .7, CT = Math.cos(TH), ST = Math.sin(TH), D = 4.2, U = 142, F = U * D, CX = 195, CY = 372, V0 = 222;
  const EYE = [0, D * ST, D * CT], DS = .3, FLOOR = -1.05, SEAT = 1.17;
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x)), mix = (a, b, t) => a + (b - a) * t;
  const lin = h => [1, 3, 5].map(i => Math.pow(parseInt(h.slice(i, i + 2), 16) / 255, 2.2));
  const CAT = {hlbka: lin('#2e5fd6'), iskra: lin('#c2391f'), anonie: lin('#f2be2e'), ulet: lin('#187a48'), kto: lin('#7350cc'), prd: lin('#1f5c66')};
  const ICN = ['hlbka', 'iskra', 'anonie', 'ulet', 'kto', 'prd'];
  const hash = s => { let h = 7; for (const c of String(s)) h = (h * 31 + c.charCodeAt(0)) >>> 0; return h; };

  /* ---------- matematika ---------- */
  const mul4 = (a, b) => { const o = new Float32Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3]; return o; };
  const qm = (a, b) => [a[3] * b[0] + a[0] * b[3] + a[1] * b[2] - a[2] * b[1], a[3] * b[1] - a[0] * b[2] + a[1] * b[3] + a[2] * b[0], a[3] * b[2] + a[0] * b[1] - a[1] * b[0] + a[2] * b[3], a[3] * b[3] - a[0] * b[0] - a[1] * b[1] - a[2] * b[2]];
  const qa = (x, y, z, a) => { const s = Math.sin(a / 2); return [x * s, y * s, z * s, Math.cos(a / 2)]; };
  const qn = q => { const l = Math.hypot(...q) || 1; return q.map(x => x / l); };
  const qr = (q, v) => { const [x, y, z, w] = q, tx = 2 * (y * v[2] - z * v[1]), ty = 2 * (z * v[0] - x * v[2]), tz = 2 * (x * v[1] - y * v[0]); return [v[0] + w * tx + y * tz - z * ty, v[1] + w * ty + z * tx - x * tz, v[2] + w * tz + x * ty - y * tx]; };
  const slerp = (a, b, t) => { const d = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3], s = d < 0 ? -1 : 1; return qn(a.map((x, i) => mix(x, b[i] * s, t))); };
  const qe = (yaw, pitch = 0, roll = 0) => qm(qa(0, 1, 0, yaw), qm(qa(1, 0, 0, pitch), qa(0, 0, 1, roll)));
  const I4 = [0, 0, 0, 1];
  const trs = (p, q = I4, s = 1) => {
    const [x, y, z, w] = q, [a, b, c] = typeof s === 'number' ? [s, s, s] : s;
    return new Float32Array([(1 - 2 * (y * y + z * z)) * a, 2 * (x * y + z * w) * a, 2 * (x * z - y * w) * a, 0, 2 * (x * y - z * w) * b, (1 - 2 * (x * x + z * z)) * b, 2 * (y * z + x * w) * b, 0, 2 * (x * z + y * w) * c, 2 * (y * z - x * w) * c, (1 - 2 * (x * x + y * y)) * c, 0, p[0], p[1], p[2], 1]);
  };
  // bod v priestore → súradnice stola (šírka 390), s = koľko px má jednotka
  const proj = p => { const d = D - p[1] * ST - p[2] * CT, s = F / d; return {x: CX + p[0] * s, y: CY - (p[1] * CT - p[2] * ST) * s, s}; };

  /* ---------- tvary: [poloha 3, normála 3, uv 2, stena 1] ---------- */
  // profil otočený okolo osi y; bod zapísaný dvakrát = ostrá hrana. wob mení výšku podľa uhla (koruna, škrupina).
  function lathe(pts, seg = 44, wob) {
    const v = [], ix = [], n = pts.length, nr = pts.map((p, i) => {
      let a = pts[i - 1] || p, b = pts[i + 1] || p;
      if (a[0] === p[0] && a[1] === p[1]) a = p; if (b[0] === p[0] && b[1] === p[1]) b = p;
      const dx = b[0] - a[0], dy = b[1] - a[1], l = Math.hypot(dx, dy) || 1; return [-dy / l, dx / l];
    });
    for (let j = 0; j <= seg; j++) { const a = j / seg * Math.PI * 2, c = Math.cos(a), s = Math.sin(a);
      for (let i = 0; i < n; i++) v.push(pts[i][0] * c, pts[i][1] + (wob ? wob(j, i) : 0), pts[i][0] * s, nr[i][0] * c, nr[i][1], nr[i][0] * s, j / seg, i / (n - 1), 0); }
    for (let j = 0; j < seg; j++) for (let i = 0; i < n - 1; i++) { const a = j * n + i, b = a + n; ix.push(a, b, a + 1, b, b + 1, a + 1); }
    return {v, ix};
  }
  // Doska je superelipsa (medzi kruhom a obdĺžnikom) s polosami TA, TB. Na širokej obrazovke sa natiahne do strán.
  let TA = 1.1, TB = 1.06; const TE = 2.5;
  function edge(r) { // uhol od teba doľava → bod na kraji a smer von
    const x = -Math.sin(r), z = Math.cos(r), k = Math.pow(Math.pow(Math.abs(x), TE) + Math.pow(Math.abs(z), TE), -1 / TE), X = x * k, Z = z * k;
    const nx = Math.sign(X) * Math.pow(Math.abs(X), TE - 1) / TA, nz = Math.sign(Z) * Math.pow(Math.abs(Z), TE - 1) / TB, l = Math.hypot(nx, nz); return {x: X * TA, z: Z * TB, nx: nx / l, nz: nz / l};
  }
  const inT = (x, z, m = 1) => Math.pow(Math.abs(x / TA), TE) + Math.pow(Math.abs(z / TB), TE) < m;
  function slab(pts, seg = 160) { // ako lathe, len namiesto kruhu ide po kraji stola
    const m = lathe(pts, seg), n = pts.length;
    for (let j = 0; j <= seg; j++) { const e = edge(j / seg * Math.PI * 2 - Math.PI / 2);
      for (let i = 0; i < n; i++) { const o = (j * n + i) * 9, a = j / seg * Math.PI * 2, h = m.v[o + 3] * Math.cos(a) + m.v[o + 5] * Math.sin(a); m.v[o] = e.x * pts[i][0]; m.v[o + 2] = e.z * pts[i][0]; m.v[o + 3] = e.nx * h; m.v[o + 5] = e.nz * h; } }
    return m;
  }
  function ball(r = 1, seg = 48, n = 32) { const p = []; for (let i = 0; i <= n; i++) { const a = i / n * Math.PI; p.push([Math.max(1e-4, Math.sin(a)) * r, Math.cos(a) * r]); } const m = lathe(p, seg); for (let i = 0; i < m.v.length; i += 9) for (let k = 0; k < 3; k++) m.v[i + 3 + k] = m.v[i + k] / r; return m; }
  const smn = (a, b, k) => { const h = Math.max(k - Math.abs(a - b), 0) / k; return Math.min(a, b) - h * h * k * .25; }, smx = (a, b, k) => -smn(-a, -b, k);
  const cpT = (x, y, z, a, b, c, d, e, f) => { d -= a; e -= b; f -= c; return clamp(((x - a) * d + (y - b) * e + (z - c) * f) / (d * d + e * e + f * f), 0, 1); };
  const cpl = (x, y, z, a, b, c, d, e, f, r0, r1) => { const t = cpT(x, y, z, a, b, c, d, e, f); return Math.hypot(x - a - (d - a) * t, y - b - (e - b) * t, z - c - (f - c) * t) - mix(r0, r1, t); };
  function sculpt(f, lo, hi, h0, occ, uv, lod = 1) { // f = tvar, occ = všetko, čo naň vrhá tieň, uv = váha ruky a poloha na rukáve
    const h = h0 * lod, n = lo.map((a, i) => Math.ceil((hi[i] - a) / h / 4) * 4), nx = n[0] + 1, ny = n[1] + 1, V = new Float32Array(nx * ny * (n[2] + 1)).fill(NaN), at = (i, j, k) => i + nx * (j + ny * k), act = [], far = [];
    for (let k = 0; k < n[2]; k += 4) for (let j = 0; j < n[1]; j += 4) for (let i = 0; i < n[0]; i += 4) {
      const c = f(lo[0] + (i + 2) * h, lo[1] + (j + 2) * h, lo[2] + (k + 2) * h); if (Math.abs(c) > h * 5.2) { far.push(i, j, k, c); continue; } act.push(i, j, k);
      for (let c2 = 0; c2 <= 4; c2++) for (let b = 0; b <= 4; b++) for (let a = 0; a <= 4; a++) { const q = at(i + a, j + b, k + c2); if (V[q] !== V[q]) V[q] = f(lo[0] + (i + a) * h, lo[1] + (j + b) * h, lo[2] + (k + c2) * h); }
    }
    for (let m = 0; m < far.length; m += 4) for (let c2 = 0; c2 <= 4; c2++) for (let b = 0; b <= 4; b++) for (let a = 0; a <= 4; a++) { const q = at(far[m] + a, far[m + 1] + b, far[m + 2] + c2); if (V[q] !== V[q]) V[q] = far[m + 3]; }
    const v = [], ix = [], id = new Map(), S = [0, 1, nx, nx + 1, nx * ny, nx * ny + 1, nx * ny + nx, nx * ny + nx + 1], E = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 2], [1, 3], [4, 6], [5, 7], [0, 4], [1, 5], [2, 6], [3, 7]], e = h0 * .6;
    for (let m = 0; m < act.length; m += 3) for (let c = 0; c < 4; c++) for (let b = 0; b < 4; b++) for (let a = 0; a < 4; a++) {
      const i = act[m] + a, j = act[m + 1] + b, k = act[m + 2] + c, q = at(i, j, k); let neg = 0; for (let s = 0; s < 8; s++) if (V[q + S[s]] < 0) neg++; if (!neg || neg === 8) continue;
      let x = 0, y = 0, z = 0, c1 = 0; for (const [s, u] of E) { const A = V[q + S[s]], B = V[q + S[u]]; if (A < 0 === B < 0) continue; const w = A / (A - B); x += mix(s & 1, u & 1, w); y += mix(s >> 1 & 1, u >> 1 & 1, w); z += mix(s >> 2, u >> 2, w); c1++; }
      x = lo[0] + (i + x / c1) * h; y = lo[1] + (j + y / c1) * h; z = lo[2] + (k + z / c1) * h; let N;
      for (let it = 0; it < 2; it++) { const p = f(x + e, y - e, z - e), r = f(x - e, y - e, z + e), s = f(x - e, y + e, z - e), u = f(x + e, y + e, z + e); N = [p - r - s + u, -p - r + s + u, -p + r - s + u]; const l = Math.hypot(...N) || 1; N = N.map(w => w / l); if (!it) { const d = clamp(f(x, y, z), -h * .7, h * .7); x -= N[0] * d; y -= N[1] * d; z -= N[2] * d; } }
      let ao = 0; for (let s = 1; s < 5; s++) { const d = h0 * 2.2 * s; ao += Math.max(0, d - occ(x + N[0] * d, y + N[1] * d, z + N[2] * d)) / d * (.42 - .06 * s); }
      const w = uv ? uv(x, y, z) : [0, 0]; id.set(q, v.length / 9); v.push(x, y, z, N[0], N[1], N[2], w[0], w[1], clamp(1 - ao, 0, 1));
    }
    const T = [[1, nx, nx * ny], [nx, nx * ny, 1], [nx * ny, 1, nx]];
    for (const [q, i0] of id) for (const [dx, dy, dz] of T) { if (V[q] < 0 === V[q + dx] < 0) continue; const a = id.get(q - dy), b = id.get(q - dz), c = id.get(q - dy - dz); if (a === undefined || b === undefined || c === undefined) continue; ix.push(i0, a, c, i0, c, b); }
    return {v: new Float32Array(v), ix: new Uint16Array(ix)};
  }
  // steny v poradí ako ORI v hre: +z, +x, -z, -x, +y, -y
  const AX = [[0, 0, 1], [1, 0, 0], [0, 0, -1], [-1, 0, 0], [0, 1, 0], [0, -1, 0]];
  const RT = [[1, 0, 0], [0, 0, -1], [-1, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 0]], UPV = [[0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 0, -1], [0, 0, 1]];
  function box(hx, hy, hz, r, n = 8) {
    const v = [], ix = [], h = [hx, hy, hz];
    for (let f = 0; f < 6; f++) { const b = v.length / 9;
      for (let j = 0; j <= n; j++) for (let i = 0; i <= n; i++) {
        const a = i / n * 2 - 1, c = j / n * 2 - 1, p = [0, 1, 2].map(k => (AX[f][k] + RT[f][k] * a + UPV[f][k] * c) * h[k]);
        const q = p.map((x, k) => clamp(x, -h[k] + r, h[k] - r)); let d = p.map((x, k) => x - q[k]); const l = Math.hypot(...d);
        d = l > 1e-6 ? d.map(x => x / l) : AX[f]; v.push(...q.map((x, k) => x + d[k] * r), ...d, i / n, j / n, f);
      }
      for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) { const a = b + j * (n + 1) + i; ix.push(a, a + 1, a + n + 1, a + 1, a + n + 2, a + n + 1); } }
    return {v, ix};
  }

  /* ---------- shadre ---------- */
  const NOISE = `
#define S3(r,g,b) pow(vec3(r,g,b),vec3(2.2))
float h1(float n){return fract(sin(n*127.1)*43758.5453);}
float h2(vec2 p){p=fract(p*vec2(123.34,456.21));p+=dot(p,p+45.32);return fract(p.x*p.y);}
float vn(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(h2(i),h2(i+vec2(1,0)),f.x),mix(h2(i+vec2(0,1)),h2(i+vec2(1,1)),f.x),f.y);}
float fb(vec2 p){return vn(p)*.55+vn(p*2.1+7.)*.28+vn(p*4.3+3.)*.17;}
vec2 vor(vec2 p,float t){vec2 n=floor(p),f=fract(p);float a=8.,b=8.;for(int j=-1;j<=1;j++)for(int i=-1;i<=1;i++){vec2 g=vec2(i,j);vec2 o=vec2(h2(n+g),h2(n+g+31.7));o=.5+.42*sin(t+6.283*o);float d=length(g+o-f);if(d<a){b=a;a=d;}else if(d<b)b=d;}return vec2(a,b-a);}
`;
  // pozadie sveta: p je v polomeroch stola od jeho stredu, y hore
  const BACK = `
uniform float uT; uniform float uAspect; uniform float uFlash; uniform vec2 uLook; uniform vec2 uTb; uniform sampler2D uWall;
// bod obrazovky → bod na podlahe (y = -1.05)
vec2 flr(vec2 p){float z=(-.803-1.161*p.y)/(.6442-.1821*p.y);return vec2(p.x*(4.876-z*.7648)/4.2,z);}
float ln(float d,float w){float a=fwidth(d)+1e-4;return smoothstep(w+a,w-a*.2,abs(d));}
// záhrada: kamenná dlažba, za ňou tráva, svetlo z girlandy
vec3 yard(vec2 f){
  float row=floor(f.y/.58),o=h1(row+3.)*.9,u=f.x/.92+o;vec2 id=vec2(floor(u),row),q=vec2(fract(u)*.92,fract(f.y/.58)*.58);
  float e=min(min(q.x,.92-q.x),min(q.y,.58-q.y)),aa=fwidth(f.y)*1.2+.002;
  vec3 c=mix(S3(.62,.59,.58),S3(.74,.69,.65),h2(id))*(.84+.3*fb(f*5.+id));
  c*=mix(.42,1.,smoothstep(.008,.022+aa,e));
  float l=dot(f*vec2(.8,1.),f*vec2(.8,1.));
  float g=smoothstep(-3.05,-3.35,f.y+.12*vn(vec2(f.x*5.,1.)));
  c=mix(c,S3(.27,.42,.22)*(.7+.6*vn(f*vec2(26.,9.))),g);
  return c*(vec3(.17,.17,.25)+vec3(1.12,.86,.60)*(.95*exp(-l*.11)+.08));
}
// štúdio: podlaha
vec3 stud(vec2 f){
  float r=f.x/.34,i=floor(r);float e=min(fract(r),1.-fract(r))*.34;
  vec3 c=mix(S3(.27,.23,.22),S3(.34,.29,.27),h1(i))*(.8+.35*vn(vec2(f.x*30.,f.y*2.+i*9.)));c*=mix(.5,1.,smoothstep(.0,.012+fwidth(f.x),e));
  return c*(vec3(.26,.25,.30)+vec3(1.0,.72,.48)*exp(-dot(f,f)*.16)+vec3(.55,.16,.80)*exp(-dot(f-vec2(-2.9,-.9),f-vec2(-2.9,-.9))*.5)+vec3(.08,.62,.62)*exp(-dot(f-vec2(2.9,-.9),f-vec2(2.9,-.9))*.5));
}
vec3 back(int w,vec2 p){
  if(w==1){
    vec3 c=mix(S3(.02,.07,.22),S3(.10,.42,.80),smoothstep(-.6,2.9,p.y));
    vec2 q=p-vec2(.5,4.2);float a=atan(q.x,-q.y);
    float r=vn(vec2(a*9.+uT*.12,1.))*vn(vec2(a*21.-uT*.17,4.));
    c+=S3(.45,.80,1.)*r*.55*smoothstep(5.2,1.2,length(q))*smoothstep(-.3,1.6,p.y);
    // veľryba, ktorá sa nikam neponáhľa
    float wx=mod(uT*.13+1.6,7.)-3.5;vec2 b=p-vec2(wx,1.62+.09*sin(uT*.5));b.y-=.05*sin(b.x*2.-uT*.9);
    float body=length(b/vec2(.86,.25))-1.;
    float tail=length((b-vec2(-.93,.05+.05*sin(uT*.9)))/vec2(.17,.1+.09*smoothstep(-.85,-1.1,b.x)))-1.;
    float stem=length((b-vec2(-.72,.02))/vec2(.32,.085))-1.;
    float fin=length((b-vec2(.22,-.25-.4*(.22-b.x)))/vec2(.2,.07))-1.;
    float m=min(min(body,stem),min(tail,fin));
    vec3 wc=mix(S3(.05,.20,.46),S3(.20,.48,.76),smoothstep(-.02,-.2,b.y)*.55);
    wc*=1.-.25*smoothstep(.5,.9,sin(b.y*90.))*smoothstep(-.04,-.1,b.y);
    if(length((b-vec2(.6,-.02))*vec2(1.,1.2))<.018)wc=S3(.95,.98,1.);
    return mix(wc,c,smoothstep(-.02,.05,m));
  }
  if(w==2){
    float n=fb(p*vec2(.9,1.7)+vec2(uT*.09,-uT*.02)),n2=fb(p*vec2(1.8,3.)+vec2(-uT*.13,n*2.));
    vec3 c=mix(S3(.13,.03,.05),S3(.62,.16,.08),n*n2*2.4);
    c+=S3(1.,.45,.12)*.55*exp(-abs(p.y-.6)*2.1)*(.6+.4*n);
    // sopka
    float s=.66+max(0.,1.02-abs(p.x-.75)*1.15)+.1*vn(vec2(p.x*9.,2.))-.16*smoothstep(.14,.0,abs(p.x-.75));
    float m=smoothstep(.01,-.01,p.y-s);
    vec3 v=S3(.10,.03,.05);float cr=abs(p.x-.75-.09*sin(p.y*9.)-.05*vn(vec2(p.y*7.,9.)));
    v+=S3(1.,.42,.08)*smoothstep(.05,.0,cr*(1.8-p.y*.4))*(.7+.3*sin(uT*3.+p.y*14.))*2.;
    c+=S3(1.,.5,.15)*1.1*exp(-length((p-vec2(.75,1.62))*vec2(1.5,1.))*2.4);
    c=mix(c,v,m);
    // blesk raz za čas
    float k=floor(uT*.42),f=fract(uT*.42),on=step(.45,h1(k))*exp(-f*9.);
    float bx=(h1(k+3.)-.5)*2.6-.4,x=bx+.32*(vn(vec2(p.y*3.,k))-.5)+.1*(vn(vec2(p.y*13.,k))-.5);
    c+=S3(1.,.86,.78)*on*(smoothstep(.028,.0,abs(p.x-x))*step(.75,p.y)*3.+.35)*(1.-m);
    return c;
  }
  if(w==3){
    // deň a noc, rozseknuté presne na polovicu
    float e=p.x+.035*sin(p.y*5.+uT*.6);
    vec2 s=p-vec2(-.72,1.52);float a=atan(s.y,s.x),l=length(s);
    vec3 d=mix(S3(.95,.74,.18),S3(.90,.60,.10),step(.5,fract(a*2.546+uT*.05)));
    d=mix(S3(.99,.95,.84),d,smoothstep(.30,.31,l));
    vec2 o=p-vec2(.74,1.55);float moon=smoothstep(.30,.29,length(o))*smoothstep(.25,.26,length(o-vec2(.13,.07)));
    vec3 n=S3(.10,.10,.13);vec2 g=floor(p*7.),q=fract(p*7.)-.5;float st=h2(g);
    n+=S3(.95,.80,.35)*step(.86,st)*smoothstep(.09,.0,length(q-(vec2(h2(g+3.),h2(g+9.))-.5)*.6))*(.5+.5*sin(uT*2.+st*90.));
    n=mix(n,S3(.95,.75,.18),moon);
    return mix(d,n,smoothstep(-.008,.008,e));
  }
  if(w==4){
    float n=fb(p*.9+vec2(uT*.01,2.)),n2=fb(p*2.+n*2.2);
    vec3 c=mix(S3(.02,.05,.07),S3(.05,.42,.30),n*n2*1.9)+S3(.45,.12,.42)*pow(fb(p*1.2+9.),3.)*1.1;
    for(int i=0;i<2;i++){float z=6.+float(i)*7.;vec2 r=p*z+vec2(uT*.05,0.),g=floor(r),q=fract(r)-.5;float s=h2(g+float(i)*17.);
      c+=step(.8,s)*smoothstep(.13,.0,length(q-(vec2(h2(g+3.),h2(g+8.))-.5)*.6))*(.55+.45*sin(uT*1.5+s*70.))*vec3(.9,1.,.95);}
    vec2 o=p-vec2(.72,1.62);float R=.44,l=length(o);
    vec2 r=vec2(o.x*.95+o.y*.31,(-o.x*.31+o.y*.95)*3.6);float rl=length(r);
    float ring=smoothstep(.60,.62,rl)*smoothstep(.90,.88,rl)*(.55+.45*sin(rl*70.));
    vec3 pc=mix(S3(.93,.56,.30),S3(.98,.85,.62),vn(vec2(o.x*.6+uT*.02,(o.y*.95-o.x*.31)*11.)));
    pc*=.10+1.05*smoothstep(-.35,.42,dot(o,vec2(-.7,.7))/R);
    float front=step(r.y,0.);
    c=mix(c,S3(.90,.80,.62)*.85,ring*(1.-front)*.85);
    c=mix(c,pc,smoothstep(R,R-.012,l));
    c=mix(c,S3(.96,.86,.68),ring*front*.9);
    return c;
  }
  if(w==5){
    vec3 c=mix(S3(.05,.03,.12),S3(.24,.14,.44),exp(-length(p-vec2(0.,.6))*1.15));
    c*=.72+.28*smoothstep(-.4,.8,sin(p.x*13.+sin(p.y*1.4)*.8));
    // oči v tme: každý pár žmurká po svojom a pozerá na toho, kto je na ťahu
    for(int k=1;k>=0;k--){
    vec2 z=k==0?vec2(1.55,2.3):vec2(2.9,4.1);vec2 u=p*z+vec2(k==0?.5:.1,k==0?.12:.4),g=floor(u);float s=h2(g+float(k)*11.);
    if((g.y+.5-(k==0?.12:.4))/z.y>.8&&s>(k==0?.5:.62)){vec2 q=(fract(u)-.5)/z-(vec2(h2(g+5.),h2(g+6.))-.5)*.12;
      float cy=fract(uT*(.09+.07*s)+s*9.),op=smoothstep(.0,.03,abs(cy-.5))*step(.12,cy);
      float R=(k==0?.085:.05)*(.8+.4*s);q.x=abs(q.x)-R*1.16;float e=length(q/vec2(R,R*max(.02,op)));
      vec2 lk=normalize(uLook-(p-q)+1e-3)*R*.36;lk.x*=p.x*z.x+.5-g.x>.5?1.:1.;
      vec2 qq=(fract(u)-.5)/z-(vec2(h2(g+5.),h2(g+6.))-.5)*.12;qq.x-=sign(qq.x)*R*1.16;
      vec3 ec=mix(S3(.98,.92,.72),S3(.05,.03,.10),smoothstep(R*.52,R*.46,length(qq-lk)));
      c=mix(c,ec*(k==0?.85:.3),smoothstep(1.06,.96,e)*step(.05,op));}}
    return c;
  }
  if(w==6){
    // štúdio: tehlová stena s regálmi je nakreslená vo wall(), tu sa len postaví za stôl (rovina z = -1.75)
    float y=(p.y*5.5384-4.735)/(3.2122+p.y*.6442);if(y<-1.05){vec2 f=flr(p);return stud(f)*mix(.35,1.,smoothstep(.0,.4,f.y+1.75));}
    float x=p.x*(5.5384-y*.6442)/4.2;vec3 c=pow(textureLod(uWall,vec2((x+4.2)/8.4,1.-(min(y,1.94)+1.05)/3.),0.).rgb,vec3(2.2));
    c=c*1.5+c*c*1.2;c*=mix(.45,1.,smoothstep(.0,.3,y+1.05));return c*smoothstep(2.6,1.5,y);
  }
  // záhrada po západe slnka: obloha, kopce, stromy, girlanda so žiarovkami
  const float Z=1.02;if(p.y<Z)return yard(flr(p));
  float y=p.y-Z;
  vec3 c=mix(S3(.95,.62,.40),S3(.66,.40,.42),smoothstep(.05,.62,y));c=mix(c,S3(.24,.25,.42),smoothstep(.38,1.35,y));c=mix(c,S3(.075,.10,.21),smoothstep(1.1,2.7,y));
  float cl=fb(vec2(p.x*.55+3.,p.y*3.4));c=mix(c,c*1.3+S3(.35,.16,.12)*.35,smoothstep(.50,.74,cl)*smoothstep(1.7,.4,y)*.6);
  vec2 sg=floor(p*8.),sq=fract(p*8.)-.5;float ss=h2(sg);c+=vec3(.9,.92,1.)*step(.9,ss)*smoothstep(.06,.0,length(sq-(vec2(h2(sg+3.),h2(sg+9.))-.5)*.7))*smoothstep(1.3,2.4,y)*.6;
  float a=fwidth(p.y)*1.3,h1a=.30+.13*sin(p.x*1.15+.7)+.05*sin(p.x*2.9+2.);
  c=mix(c,mix(S3(.52,.35,.38),S3(.36,.27,.35),smoothstep(.45,.05,y)),smoothstep(a,-a,y-h1a));
  // vzdialené stromy, cyprusy a hustý živý plot
  float b1=.21+.20*vn(vec2(p.x*1.25+4.,1.))+.07*vn(vec2(p.x*5.,3.))+.025*vn(vec2(p.x*19.,6.));
  c=mix(c,mix(S3(.27,.27,.33),S3(.20,.22,.28),smoothstep(.0,.35,y)),smoothstep(a,-a,y-b1));
  float s0=.74,k0=floor(p.x/s0),r0=h1(k0+5.),dx=(fract(p.x/s0)-.5+(r0-.5)*.5)*s0;
  float cy=(.42+.34*r0)*(1.-pow(abs(dx)/(.075+.03*h1(k0+9.)),1.6))-.05*vn(vec2(p.x*40.,y*22.));if(h1(k0+2.)<.35)cy=0.;
  c=mix(c,S3(.12,.19,.20)*(.8+.45*vn(p*vec2(46.,20.)))+S3(.45,.26,.18)*.25*smoothstep(.02,-.05,dx)*smoothstep(.0,.5,y),smoothstep(a,-a,y-cy));
  float hd=.13+.05*vn(vec2(p.x*2.3,2.))+.030*vn(vec2(p.x*11.,5.))+.014*vn(vec2(p.x*31.,8.)),lf=vn(p*30.)*.6+vn(p*64.+3.)*.4;
  c=mix(c,mix(S3(.11,.18,.15),S3(.25,.37,.24),lf*smoothstep(-.05,.2,y))*mix(.55,1.15,smoothstep(.0,.16,y)),smoothstep(a,-a,y-hd));
  for(int k=0;k<2;k++){float P=2.5,y0=k==0?1.56:2.30,of=k==0?.22:.71;
    #define SAG(X) (y0+.85*(fract((X)/P+of)-.5)*(fract((X)/P+of)-.5))
    c=mix(c,S3(.05,.06,.10),ln(p.y-SAG(p.x),.003)*.85);
    for(int i=-1;i<=1;i++){float bx=(floor(p.x/.3125)+.5+float(i))*.3125;vec2 q=p-vec2(bx,SAG(bx)-.035);float l=length(q*vec2(1.,.86));
      c+=vec3(1.25,.74,.32)*(.55*exp(-l*17.)+.10*exp(-l*4.6));c=mix(c,vec3(2.6,1.9,1.05),smoothstep(.026,.017,l));}}
  return c;
}
uniform int uW0,uW1; uniform float uFr; uniform vec3 uImp; uniform vec2 uImpS;
vec3 fin(vec3 c,vec2 fc){c+=uFlash*vec3(1.,.97,.9)*.8;c=c*(1.+c*.12)/(1.+c*.42);c=pow(max(c,0.),vec3(1./2.2));return c+(h2(fc+fract(uT)*91.)-.5)*.018;}
`;
  const VBG = `#version 300 es
void main(){vec2 p=vec2((gl_VertexID<<1)&2,gl_VertexID&2);gl_Position=vec4(p*2.-1.,.99999,1.);}`;
  const FBG = `#version 300 es
precision highp float;precision highp int;out vec4 o;uniform vec4 uV;` + NOISE + BACK + `
void main(){vec2 p=(gl_FragCoord.xy-uV.xy)/uV.z;float d=1.1+2.6*length(p-uImpS)+.18*vn(p*6.);
  int w=d<uFr?uW1:uW0;vec3 c=back(w,p);
  c+=vec3(1.,.95,.84)*smoothstep(.34,.0,abs(d-uFr))*step(.01,uFr)*1.3;
  float top=gl_FragCoord.y/uV.w;c*=1.-.42*smoothstep(.78,1.,top);
  o=vec4(fin(c,gl_FragCoord.xy),1.);}`;
  const FCP = `#version 300 es
precision mediump float;out vec4 o;uniform sampler2D uBg;void main(){o=texelFetch(uBg,ivec2(gl_FragCoord.xy),0);}`;
  const VS = `#version 300 es
layout(location=0) in vec3 aP;layout(location=1) in vec3 aN;layout(location=2) in vec2 aU;layout(location=3) in float aF;
uniform mat4 uVP,uM,uLP;uniform vec3 uHa,uHb;out vec3 vP,vN,vO,vK;out vec2 vU;out float vF;out vec3 vS;
void main(){vec4 w=uM*vec4(aP+(aP.x>0.?uHa:uHb)*aU.x,1.);vP=w.xyz;vN=mat3(uM)*aN;vO=aP;vK=aN;vU=aU;vF=aF;vec4 s=uLP*w;vS=s.xyz*.5+.5;gl_Position=uVP*w;}`;
  const FS = `#version 300 es
precision highp float;precision highp int;precision highp sampler2DShadow;
in vec3 vP,vN,vO,vK;in vec2 vU;in float vF;in vec3 vS;out vec4 o;
uniform vec4 uV;uniform vec3 uCol,uEye,uL,uSpot;uniform int uKind;uniform float uGloss,uEmi,uShOn,uGold;
uniform vec4 uA,uB,uSt;uniform vec3 uHr;uniform vec4 uScar[6];uniform float uFc[6];
uniform sampler2DShadow uSh;uniform sampler2D uIc,uBg;` + NOISE + BACK + `
const vec3 KEY[7]=vec3[7](vec3(2.55,2.05,1.42),vec3(.95,1.75,2.5),vec3(2.7,1.15,.62),vec3(2.6,2.35,1.85),vec3(1.9,2.4,2.1),vec3(.62,.46,1.0),vec3(2.3,2.0,1.7));
const vec3 SKA[7]=vec3[7](vec3(.40,.42,.58),vec3(.16,.42,.75),vec3(.42,.14,.12),vec3(.62,.55,.42),vec3(.20,.42,.36),vec3(.26,.17,.48),vec3(.40,.42,.50));
const vec3 GNA[7]=vec3[7](vec3(.26,.18,.15),vec3(.03,.09,.24),vec3(.60,.16,.04),vec3(.25,.22,.16),vec3(.14,.06,.18),vec3(.07,.04,.15),vec3(.20,.17,.16));
const vec3 FOG[7]=vec3[7](vec3(.10,.07,.09),vec3(.02,.16,.42),vec3(.22,.05,.03),vec3(.45,.30,.06),vec3(.03,.12,.09),vec3(.02,.01,.06),vec3(.06,.05,.05));
float rbx(vec2 p,float b,float r){vec2 q=abs(p)-b+r;return length(max(q,0.))+min(max(q.x,q.y),0.)-r;}
float icon(float i,vec2 u){if(u.x<0.||u.y<0.||u.x>1.||u.y>1.)return 0.;return texture(uIc,vec2((i+clamp(u.x,.01,.99))/6.,1.-u.y)).r;}
float shade(){if(uShOn<.5)return 1.;vec3 s=vS;if(s.x<0.||s.y<0.||s.x>1.||s.y>1.)return 1.;s.z-=.004;float a=0.;const float e=3.2/2048.;
  a+=texture(uSh,s+vec3(-e,-e*.4,0.));a+=texture(uSh,s+vec3(e,e*.4,0.));a+=texture(uSh,s+vec3(-e*.4,e,0.));a+=texture(uSh,s+vec3(e*.4,-e,0.));a+=texture(uSh,s+vec3(-e*.5,-e*.5,0.)*.7);a+=texture(uSh,s+vec3(e*.5,e*.5,0.)*.7);return a/6.;}
float caus(vec2 q){vec2 p=mod(q*5.2,6.283)-250.,i=p;float c=1.,t=uT*.55+23.;for(int n=0;n<4;n++){float k=t*(1.-3.5/float(n+1));i=p+vec2(cos(k-i.x)+sin(k+i.y),sin(k-i.y)+cos(k+i.x));c+=1./length(vec2(p.x/(sin(i.x+k)/.005),p.y/(cos(i.y+k)/.005)));}c=1.17-pow(c/4.,1.4);return clamp(pow(abs(c),8.),0.,1.);}
vec2 vU2(){return vO.xz;}
void main(){
  vec3 N=normalize(vN),V=normalize(uEye-vP);
  float d=distance(vP,uImp)+.1*(vn(vP.xz*7.)-.5);int w=d<uFr?uW1:uW0;
  vec3 al=uCol;float gl=uGloss;vec3 em=uCol*uEmi;float ao=1.;vec2 bp=(gl_FragCoord.xy-uV.xy)/uV.z;
  if(uKind==1){ // doska stola: lepené dubové lamely, orechový lem s mosadznou linkou, v strede podložka
    vec2 p=vP.xz;float r=pow(pow(abs(p.x/uTb.x),2.5)+pow(abs(p.y/uTb.y),2.5),.4),z=p.y/.112+.5,row=floor(z),u=p.x/.80+h1(row+3.)*.9,aw=fwidth(p.y)*.8+.0008,ar=fwidth(r)+.001;
    vec2 id=vec2(floor(u),row),q=vec2(fract(u)*.80,fract(z)*.112);float e=min(min(q.x,.80-q.x),min(q.y,.112-q.y)),k=h2(id+3.);
    float wv=vn(vec2(p.x*1.5+k*40.,p.y*6.)),ring=abs(fract((p.y+wv*.055)*(15.+12.*k)+k*7.)-.5)*2.,g=vn(vec2(p.x*5.+k*30.,p.y*95.)),g2=vn(vec2(p.x*22.+k*9.,p.y*260.));
    al=mix(S3(.70,.47,.28),S3(.90,.70,.46),smoothstep(.1,.9,k));al*=.88+.15*smoothstep(.1,.9,ring);al*=.90+.13*g+.06*g2;
    vec2 kn=(q-vec2(.18+.4*h2(id+7.),.056))/vec2(.045,.02);al*=1.-.5*step(.86,h2(id+9.))*exp(-dot(kn,kn));
    float seam=1.-smoothstep(.0,.0012+aw,e);al*=1.-.36*seam;gl=.5*(1.-seam*.6);
    float bd=smoothstep(.888-ar,.888+ar,r);al=mix(al,S3(.40,.235,.14)*(.78+.3*g+.12*g2),bd);float br=smoothstep(.0055+ar,.0055,abs(r-.888));al=mix(al,S3(.95,.74,.38),br*.9);gl=mix(gl,.95,br);
    vec2 m=(p-vec2(0.,-.10))/vec2(uTb.x*.50,uTb.y*.45);float mr=pow(pow(abs(m.x),3.)+pow(abs(m.y),3.),.3333),am=fwidth(mr)+.001;
    if(w==2){float c=seam+smoothstep(.07,.0,vor(p*2.6,.0).y)*.9;al*=.42;em+=S3(1.,.36,.05)*c*(1.5+.7*sin(uT*2.2+p.x*5.+row));}
    float s=step(0.,p.x+.03*sin(p.y*7.+uT*.6));if(w==3)al=mix(al*S3(1.,.90,.55)*1.2,S3(.17,.16,.19)*(.7+.6*g),s);
    if(w==5)al*=S3(.85,.8,1.);
    if(w!=6){float in1=smoothstep(1.+am,1.-am,mr);vec3 mc=w==0?S3(.15,.19,.36):w==1?S3(.07,.20,.38):w==2?S3(.20,.08,.08):w==3?mix(S3(.97,.92,.78),S3(.10,.10,.14),s):w==4?S3(.07,.23,.23):S3(.25,.17,.47);
      al*=1.-.45*smoothstep(1.07,1.,mr);mc*=.78+.26*vn(p*95.)+.14*vn(p*31.);float st=smoothstep(.009+am,.009-am*.5,abs(mr-.93))*step(.32,fract(atan(m.y,m.x)*11.));mc=mix(mc,w==3?mix(S3(.75,.55,.14),S3(.9,.75,.3),s):S3(.93,.86,.72),st*.85);
      mc*=1.+.35*smoothstep(.02,.0,abs(mr-.985));al=mix(al,mc,in1);gl=mix(gl,.03,in1);em*=1.-in1;}
    for(int i=0;i<6;i++){vec4 s=uScar[i];if(s.w<=0.)continue;vec2 q=p-s.xy;float l=length(q);if(l>s.w)continue;float a=atan(q.y,q.x)+s.z,j=a*1.12+.35*vn(vec2(l*22.,s.z))+floor(l*14.)*.0;
      float c=smoothstep(.10,.0,abs(fract(j)-.5)*l*7.+l/s.w*.09)*smoothstep(s.w,s.w*.25,l);float dent=smoothstep(.055,.0,l);al*=1.-.8*max(c,dent);}
  }else if(uKind==2){al*=.86+.2*vn(vec2(vP.x*9.+vP.z*7.,vP.y*70.));if(uA.x>.5){float fl=abs(sin(atan(vK.x,vK.z)*15.));al*=.45+.65*fl;}if(w==3)al=vP.x<0.?S3(.80,.58,.16):S3(.13,.13,.16);}
  else if(uKind==3){ // kocka
    int f=int(vF+.5);float ci=uFc[f];int c=int(ci+.5);
    vec3 cc=c==0?S3(.18,.373,.84):c==1?S3(.76,.224,.12):c==2?S3(.95,.745,.18):c==3?S3(.094,.478,.282):c==4?S3(.45,.314,.80):S3(.122,.361,.40);
    vec2 u=vU;float sd=rbx(u-.5,.405,.12),a2=fwidth(sd)+.002;al=mix(cc,S3(.95,.925,.88),smoothstep(-a2,a2,sd));al*=1.-.28*smoothstep(.022,.0,abs(sd));
    float ic=icon(ci,(u-.5)*1.62+.5);al=mix(al,c==2?S3(.11,.11,.1):vec3(1.),ic);
    gl=.62;if(uGold>.01){vec3 go=mix(S3(.98,.76,.24),S3(.45,.26,.04),ic*.9);al=mix(al,go,uGold);gl=mix(gl,1.,uGold);em+=S3(1.,.72,.2)*uGold*.22;}
  }else if(uKind==4){ // balíček: farebný rub, inak hrany papiera
    if(vF>3.5&&vF<4.5){vec2 u=vU,q=(u-.5)*vec2(2.35,1.5);vec2 m=abs(q)-vec2(1.175,.75)+.16;float sd=length(max(m,0.))+min(max(m.x,m.y),0.)-.10,a2=fwidth(sd)+.002;al=uCol;vec3 ink=uA.y>.5?S3(.11,.11,.1):vec3(1.);
      al=mix(al,S3(.95,.925,.88),smoothstep(-a2,a2,sd+.0));al=mix(al,ink,smoothstep(.014+a2,.014,abs(sd+.09))*.45);al=mix(al,ink,icon(uA.x,q*.95+.5)*.96);gl=.42;}
    else{float s=vO.y*7.,a2=fwidth(s);al=S3(.93,.90,.84)*(1.-.30*smoothstep(.16+a2,.10,abs(fract(s)-.5))*smoothstep(.9,.3,a2));gl=.08;}
  }else if(uKind==6){ // podlaha
    vec2 p=vP.xz;float r=length(p*vec2(1.1/uTb.x,1.));vec3 bk=texelFetch(uBg,ivec2(gl_FragCoord.xy),0).rgb;
    if(w==4){discard;}
    if(w==6&&p.y<-1.74){o=vec4(bk,1.);return;}
    if(w==0||w==6){ // tá istá dlažba ako v pozadí, k tomu koberec a tiene
      float sh=shade();vec3 c=w==0?yard(p):stud(p);
      float rg=smoothstep(1.90,1.895,r);vec3 rc=w==0?S3(.17,.23,.37):S3(.17,.17,.20);rc=mix(rc,w==0?S3(.90,.84,.73):S3(.62,.36,.22),max(ln(r-1.80,.018),ln(r-1.70,.007)));rc*=(.80+.22*sin(r*150.)*smoothstep(.02,.006,fwidth(r)))*(.86+.24*vn(p*46.));
      rc*=(w==0?vec3(.34,.33,.42):vec3(.36,.38,.44))+vec3(1.75,1.35,.95)*exp(-r*r*.14);c=mix(c*mix(1.,.55,smoothstep(2.05,1.9,r)),rc,rg);
      c*=mix(.42,1.,sh)*mix(.30,1.,smoothstep(.35,1.55,r));
      c+=vec3(1.,.95,.84)*smoothstep(.16,.0,abs(d-uFr))*step(.01,uFr)*1.6;
      o=vec4(mix(fin(c,gl_FragCoord.xy),bk,smoothstep(2.0,2.55,r)),1.);return;}
    if(w==1){al=S3(.70,.66,.50)*(.75+.35*fb(p*3.));al*=.86+.14*sin(p.y*26.+3.*fb(p*2.));}
    if(w==2){vec2 v=vor(p*1.9,.0);al=S3(.17,.08,.08)*(.6+.7*fb(p*6.));em+=S3(1.,.34,.04)*smoothstep(.11,.0,v.y)*(1.8+.8*sin(uT*1.6+v.x*9.));}
    if(w==3){float s=step(0.,p.x+.03*sin(p.y*5.+uT*.6));vec2 c=floor(p*2.6);float ck=mod(c.x+c.y,2.);al=mix(mix(S3(.95,.76,.22),S3(.88,.62,.12),ck),mix(S3(.13,.13,.16),S3(.19,.18,.22),ck),s);}
    if(w==5){al=S3(.20,.13,.36)*(.8+.2*step(.5,fract(p.y*3.)));gl=.3;}
    ao=mix(.35,1.,smoothstep(.2,1.5,r));
    vec3 A=mix(GNA[w],SKA[w],.8);float sh=shade();vec3 c=al*(A+KEY[w]*max(dot(N,uL),0.)*sh*exp(-r*r*.16))*ao+em;
    if(w==1)c+=al*caus(p*.8)*S3(.5,.9,1.)*.8;
    if(w==5){float l=distance(p,uSpot.xz);c+=al*vec3(1.6,1.35,1.)*3.*smoothstep(.62,.36,l);}
    vec3 H=normalize(uL+V);c+=pow(max(dot(N,H),0.),40.)*gl*KEY[w]*.25*sh;
    c+=vec3(1.,.95,.84)*smoothstep(.16,.0,abs(d-uFr))*step(.01,uFr)*1.6;
    o=vec4(mix(fin(c,gl_FragCoord.xy),bk,smoothstep(1.55,2.5,r)),1.);return;
  }else if(uKind==7){float l=length(vU2());o=vec4(0.,0.,0.,uA.x*pow(max(0.,1.-l),1.6));return;
  }else if(uKind==24){ // postavičky z lesklého plastu; uSt = účes a časť (0 hlava, 1 telo, 2 ruky, 3 vlasy); vF = zatienenie spočítané pri modelovaní
    float ao1=mix(.30,1.,vF),aa,nv=max(dot(N,V),0.);vec3 k=vO,wr=vec3(.10),spc=vec3(0.);float sg=0.,sp=20.,sheen=0.;int bt=int(uSt.y+.5),pt=int(uA.x+.5);
    {
      int prt=int(uSt.z+.5);k=vO/.135;aa=fwidth(k.x)+fwidth(k.y)+.004;float ax=abs(k.x),sd=sign(k.x),fz=smoothstep(.12,.30,k.z);vec3 ink=S3(.12,.09,.10);
      if(prt==2){float hd=smoothstep(.74,.78,vU.y);al=mix(al,uHr,hd);}
      if(prt==1){float y=vO.y,a2=fwidth(y)+.0006,f=step(0.,vO.z);
        if(pt==1)al=mix(al,uHr,smoothstep(.022+a2,.022-a2,abs(y+.17)));
        if(pt==2)al=mix(al,uHr,smoothstep(.017+a2,.017-a2,abs(abs(y+.17)-.045)));
        if(pt==3)al=mix(al,uHr,smoothstep(.0135+a2,.0135-a2,length(vec2(vO.x,(fract((y+.02)/.075)-.5)*.075)))*f*step(y,-.055)*step(-.28,y));
        if(pt==4){float v=.004+.062*smoothstep(-.20,.02,y);al=mix(al,uHr,smoothstep(a2,-a2,abs(vO.x)-v)*f*step(-.20,y));}}
      if(prt==0){
        float op=uA.z;vec2 g=uB.zw;
        float ey=.04,ex=.38;vec2 r=vec2(.098,.142),e=vec2(ax-ex-g.x*sd*.045,k.y-ey-g.y*.04);bool lid=op<.3;
        float bl=exp(-pow(length((vec2(ax-.66,k.y+.22))/vec2(.15,.11)),4.));al=mix(al,al*vec3(1.10,.58,.52)+vec3(.07,.0,.0),bl*.62*fz);
        float eye=lid?smoothstep(.026+aa*.6,.026-aa*.4,abs(e.y+.02-2.4*e.x*e.x))*smoothstep(.125,.105,abs(e.x)):smoothstep(1.+aa*5.,1.-aa*5.,length(e/r));al=mix(al,ink,eye*fz);sg=mix(sg,.6,eye*fz);
        if(!lid){float hl=smoothstep(.034+aa*.5,.034-aa*.5,length(e*vec2(sd,1.)-vec2(-.030,.055)));al=mix(al,vec3(1.),hl*eye*fz);}
        al=mix(al,uHr*.75,smoothstep(.026+aa*.6,.026-aa*.4,abs(k.y-ey-.255-uB.y*1.4-(k.x>0.?uB.x*.03:0.)+1.3*(ax-ex)*(ax-ex)))*smoothstep(.135,.11,abs(ax-ex))*fz);
        if((bt&2)>0){float bd=smoothstep(aa,-aa,k.y+.26-.55*ax*ax*.55)*(1.-smoothstep(1.+aa*6.,1.-aa*6.,length((k.xy-vec2(0.,-.40))/vec2(.20,.085))))*smoothstep(-.35,-.25,k.z);al=mix(al,uHr,bd);}
        if((bt&1)>0){float mu=smoothstep(1.+aa*6.,1.-aa*6.,length((vec2(ax-.115,k.y+.235+.5*(ax-.1)*(ax-.1)*2.))/vec2(.145,.058)));al=mix(al,uHr,mu*fz);}
        vec2 m=k.xy-vec2(0.,(bt&3)>0?-.40:-.27);float o1=smoothstep(.08,.24,uA.w),mw=.17,ln=smoothstep(.027+aa*.6,.027-aa*.4,abs(m.y+.02-2.0*m.x*m.x-uB.x*.12*m.x))*smoothstep(mw+.02,mw-.01,ax);al=mix(al,ink,ln*(1.-o1)*fz);
        float q0=.06+.17*uA.w,mo=smoothstep(1.+aa*6.,1.-aa*6.,length(vec2(m.x/(mw*1.05),(m.y-.02+(m.y<0.?0.:0.))/(m.y>.02?.035:q0))))*o1;vec3 mi=mix(S3(.36,.07,.09),S3(.93,.42,.42),smoothstep(aa,-aa,length((m+vec2(0.,q0))/vec2(1.,.8))-.10));al=mix(al,mi,mo*fz);
        al=mix(al,al*.16+.004,uA.y*(.65+.35*vn(k.xy*6.)));if(uA.y>.3)al=mix(al,vec3(.9),eye*uA.y*fz);
        vec2 tq=k.xy-vec2(-.20,.30);float ta=atan(tq.y,tq.x),tR=uA.x*(.47+.10*sin(ta*5.+1.)+.06*sin(ta*9.)),spl=smoothstep(.03,-.03,length(tq*vec2(1.,k.y<.3?.62:1.))-tR)*step(.01,uA.x)*smoothstep(-.3,.1,k.z);
        vec2 tc=k.xy*7.5,ti=floor(tc);float s2=smoothstep(.20,.13,length((fract(tc)-.5-.3*(vec2(h2(ti),h2(ti+5.))-.5))*vec2(1.,.65)))*step(.45,h2(ti+2.));al=mix(al,mix(S3(.95,.27,.12)*(.85+.25*vn(k.xy*7.)),S3(.99,.84,.48),s2*.9),spl);
      }
      sg=max(sg,.55);sp=110.;wr=vec3(.10);float fr=pow(1.-nv,4.);spc=vec3(.006)+fr*.22;sheen=.15;
    }
    float dl=dot(N,uL),sh=shade();vec3 nd=clamp((dl+wr)/(1.+wr),0.,1.);nd*=mix(vec3(1.),vec3(1.05,.97,.93),1.-nd);vec3 A=mix(GNA[w],SKA[w],N.y*.5+.5)*ao1,K=KEY[w]*(w==0?exp(-dot(vP.xz,vP.xz)*.12):1.);
    vec3 c=al*(A+K*.95*nd*sh*mix(.75,1.,ao1)+K*.17*nv*ao1);
    vec3 H=normalize(uL+V);c+=pow(max(dot(N,H),0.),sp)*sg*K*sh+spc*K*(sh*.8+.2);c+=al*sheen*pow(1.-nv,3.)*(A+K*.25)*ao1;
    if(w==1)c+=al*caus(vP.xz*1.2+vP.y*.4)*max(N.y,0.)*sh*S3(.55,.92,1.)*1.1;if(w==2)c+=al*S3(1.,.4,.1)*max(-N.y*.6+.4,0.)*.55*(.75+.25*sin(uT*7.+vP.x*3.));
    if(w==5){vec3 q=vP-uSpot;float l=length(q.xz-vec2(0.,.1)*q.y);c+=al*vec3(1.7,1.45,1.05)*1.15*smoothstep(.50,.24,l)*(.25+.75*max(N.y*.6+.5,0.));}if(w==3&&vP.x>0.)c*=vec3(.62,.66,.86);
    if(w==0||w==6)c+=(al*.8+.03)*(w==0?vec3(1.5,.72,.36):mix(vec3(1.15,.35,1.45),vec3(.20,1.15,1.10),smoothstep(-.35,.35,N.x)))*pow(1.-nv,2.6)*smoothstep(-.1,.9,dot(N,normalize(vec3(w==0?-.2:0.,.35,-1.))))*(w==0?1.1:1.9)*ao1;else c+=pow(1.-nv,3.5)*SKA[w]*.25*ao1;
    float fog=w==1?.16:w==5||w==0||w==6?.0:.04;c=mix(c,FOG[w],clamp(fog*(1.-vP.z)*.8,0.,.5));c+=vec3(1.,.95,.84)*smoothstep(.13,.0,abs(d-uFr))*step(.01,uFr)*1.6;o=vec4(fin(c,gl_FragCoord.xy),1.);return;
  }else if(uKind==9){vec2 q=vec2(atan(vK.x,vK.z)*9.,vK.y*11.);float m=max(abs(fract(q.x)-.5),abs(fract(q.y)-.5));al*=mix(.35,1.3,smoothstep(.34,.46,m));gl=.7;}
  else if(uKind==11){float y=vO.y/.2;al=mix(S3(.90,.20,.20),S3(.47,.36,.80),smoothstep(.15,.95,y));float ic=icon(5.,vec2(atan(vO.x,vO.z)/1.7+.5,(vO.y-.045)/.095));al=mix(al,S3(.09,.08,.12),ic);if(y>.90||y<.06)al=S3(.75,.76,.78);gl=.95;}
  float ndl=max(dot(N,uL),0.),sh=shade();vec3 A=mix(GNA[w],SKA[w],N.y*.5+.5);
  vec3 K=KEY[w]*(w==0?exp(-dot(vP.xz,vP.xz)*.12):1.);
  vec3 c=al*(A+K*ndl*sh)*ao;
  if(w==1)c+=al*caus(vP.xz*1.2+vP.y*.4)*max(N.y,0.)*sh*S3(.55,.92,1.)*1.1;
  if(w==2){float fl=.75+.25*sin(uT*7.+vP.x*3.);c+=al*S3(1.,.4,.1)*max(-N.y*.6+.4,0.)*.55*fl;}
  if(w==5){vec3 q=vP-uSpot;float l=length(q.xz-vec2(0.,.1)*q.y);c+=al*vec3(1.7,1.45,1.05)*1.15*smoothstep(.50,.24,l)*(.25+.75*max(N.y*.6+.5,0.));}
  if(w==3&&vP.x>0.)c*=vec3(.62,.66,.86);
  vec3 H=normalize(uL+V);float sp=pow(max(dot(N,H),0.),mix(10.,130.,gl))*gl;c+=sp*K*sh*.75;
  float fr=pow(1.-max(dot(N,V),0.),3.5);c+=fr*SKA[w]*(uGloss<.02?.04:.35+gl*.9);
  if((w==0||w==6)&&uGloss>.02)c+=(al*.7+.06)*(w==0?vec3(1.5,.72,.36):mix(vec3(1.15,.35,1.45),vec3(.20,1.15,1.10),smoothstep(-.35,.35,N.x)))*pow(1.-max(dot(N,V),0.),2.2)*smoothstep(-.1,.9,dot(N,normalize(vec3(w==0?-.2:0.,.35,-1.))))*(w==0?1.5:2.1);
  if(uGold>.01&&uKind==3)c+=pow(max(dot(reflect(-V,N),normalize(vec3(.3,.8,-.2))),0.),6.)*S3(1.,.85,.5)*uGold*1.2;
  c+=em;
  float fog=w==1?.16:w==5||w==0||w==6?.0:.04;c=mix(c,FOG[w],clamp(fog*(1.-vP.z)*.8,0.,.5)*(uKind==1?.5:1.));
  c+=vec3(1.,.95,.84)*smoothstep(.13,.0,abs(d-uFr))*step(.01,uFr)*1.6;
  o=vec4(fin(c,gl_FragCoord.xy),1.);
}`;
  const VSH = `#version 300 es
layout(location=0) in vec3 aP;layout(location=2) in vec2 aU;uniform mat4 uLP,uM;uniform vec3 uHa,uHb;void main(){gl_Position=uLP*uM*vec4(aP+(aP.x>0.?uHa:uHb)*aU.x,1.);}`;
  const FSH = `#version 300 es
precision mediump float;void main(){}`;
  // drobné častice sú bez stavu: všetko sa ráta z čísla vrcholu a času
  const VPT = `#version 300 es
precision highp float;precision highp int;uniform mat4 uVP;uniform float uT,uPx,uFr;uniform int uW0,uW1;uniform vec3 uImp;out vec4 vC;flat out int vW;
float h(float n){return fract(sin(n*78.233)*43758.5453);}
void main(){float i=float(gl_VertexID),a=h(i+1.),b=h(i+2.7),c=h(i+5.1),d=h(i+9.3);
  vec3 p=vec3((a-.5)*4.2,-.8+b*3.2,-1.9+c*2.9);int w=distance(p,uImp)<uFr?uW1:uW0;float s=2.,al=.5;vec3 k=vec3(1.);
  if(w==0){if(i>22.){s=0.;al=0.;}else{p.x=(a-.5)*4.6+.25*sin(uT*.35+i);p.y=-.5+b*1.9+.12*sin(uT*.5+i*2.);p.z=-1.7+c*1.6;s=2.2+d*1.8;k=vec3(1.,.86,.42);al=.85*smoothstep(.1,.9,sin(uT*(.5+d*.5)+i*2.4));}}
  if(w==6){if(i>40.){s=0.;al=0.;}p.x+=.2*sin(uT*.2+i);s=1.1+d;k=vec3(1.,.93,.84);al=.22;}
  if(w==1){p.y=-1.+mod(b*3.6+uT*(.12+.22*d),3.6);p.x+=.06*sin(uT*2.+i);s=3.+d*8.;k=vec3(.75,.93,1.);al=.55;}
  if(w==2){p.y=-1.+mod(b*3.6+uT*(.25+.5*d),3.6);p.x+=.2*sin(uT*.9+i*2.);p.z+=.1*sin(uT+i);s=2.+d*3.5;k=mix(vec3(1.,.35,.06),vec3(1.,.8,.35),a);al=.9*(.4+.6*abs(sin(uT*5.+i*3.)));}
  if(w==3){s=0.;al=0.;}
  if(w==4){p.x=(fract(a+uT*.012*(1.+d))-.5)*4.6;s=1.5+d*2.5;k=vec3(.8,1.,.92);al=.8;}
  if(w==5){p.y=-.8+mod(b*3.-uT*.03,3.);s=1.5+d*2.;k=vec3(.85,.75,1.);al=.3;}
  vW=w;vC=vec4(k,al);gl_Position=uVP*vec4(p,1.);gl_PointSize=s*uPx*4.2/gl_Position.w;if(s<.1)gl_Position=vec4(2.,2.,2.,1.);}`;
  const FPT = `#version 300 es
precision mediump float;precision highp int;in vec4 vC;flat in int vW;out vec4 o;
void main(){vec2 p=gl_PointCoord*2.-1.;float l=length(p),a=smoothstep(1.,.55,l);
  if(vW==1){a=smoothstep(1.,.88,l)*(.22+.78*smoothstep(.55,.95,l))+smoothstep(.3,.1,length(p-vec2(-.35,-.38)));}
  a*=vC.a;o=vec4(vC.rgb*a,a);}`;

  /* ---------- stav ---------- */
  let gl = null, cv = null, P = {}, G = {}, shT = null, shF = null, still = false, raf = 0, dirty = true, q = 2, slow = 0, last = 0, lastT = 0, shOn = true;
  const ev = {}; // hit(sila), slam(sila), mine(druh), land
  const L = (() => { const l = [-.42, 1.15, .5], n = Math.hypot(...l); return l.map(x => x / n); })();
  let W = 1, H = 1, view = {x: 0, y: 0, k: 1}, goal = {x: 0, y: 0, k: 1}, shown = false;
  let w0 = 0, w1 = 0, wT = -9, imp = [0, .15, 0], faces = ['hlbka', 'iskra', 'anonie', 'ulet', 'kto', 'hlbka'];
  let pls = [], actId = null, talking = false, group = false, decks = [], gold = 0, goldTo = 0, charge = 0;
  let die = {p: [0, DS / 2, -.12], q: I4}, roll = null, hits = [], scars = [], fx = [], bits = [], shake = 0, flash = 0, flo = 0, zoom = 1, propS = 0, bolt = null, noDie = false, blinkT = 2;
  let now = 0, t0 = performance.now(), look = [0, .3, 0], spot = [0, 0, 0];
  const T = () => (performance.now() - t0) / 1000;

  /* ---------- fyzika kocky ---------- */
  function rng(seed) { let s = seed % 2147483647 || 1; return () => (s = s * 16807 % 2147483647) / 2147483647; }
  // Celý hod sa spočíta dopredu. Berie sa prvý, ktorý skončí rovno na stene a neďaleko stredu stola.
  function simulate(seed, power, dir) {
    let best = null;
    for (let tr = 0; tr < 120; tr++) { // po každom nevydarenom pokuse letí kocka o kúsok rovnejšie zhora
      const r = rng(seed * 97 + tr * 7919 + 11), h = DS / 2, dt = 1 / 240, g = 13, inv = 6 / (DS * DS);
      const sp = (.7 + r() * .8 + power * .5) * Math.max(.05, 1 - tr / 30), a = dir + (r() - .5) * .7;
      let p = [Math.sin(a) * sp * .55 + (r() - .5) * .2, 3.1, Math.cos(a) * sp * .55 - .12 + (r() - .5) * .2], v = [-Math.sin(a) * sp, -2.4 - power * 6 * Math.max(.25, 1 - tr / 60), -Math.cos(a) * sp];
      let qq = qn([r() - .5, r() - .5, r() - .5, r() - .5]), w = [0, 1, 2].map(() => (r() - .5) * (13 + power * 13) * Math.max(.2, 1 - tr / 40));
      const out = [], hit = []; let rest = 0, ok = true;
      for (let s = 0; s < 240 * 3.2; s++) {
        v[1] -= g * dt; p = p.map((x, i) => x + v[i] * dt);
        const wl = Math.hypot(...w); if (wl > 1e-5) qq = qn(qm(qa(w[0] / wl, w[1] / wl, w[2] / wl, wl * dt), qq));
        let big = 0, deep = 0;
        if (p[1] < DS) for (let it = 0; it < 3; it++) for (let c = 0; c < 8; c++) {
          const o = qr(qq, [c & 1 ? h : -h, c & 2 ? h : -h, c & 4 ? h : -h]), y = p[1] + o[1]; if (y > .001) continue;
          deep = Math.max(deep, -y);
          const vx = v[0] + w[1] * o[2] - w[2] * o[1], vy = v[1] + w[2] * o[0] - w[0] * o[2], vz = v[2] + w[0] * o[1] - w[1] * o[0]; if (vy > 0) continue;
          const jn = -(1 + (vy < -.7 ? .42 : 0)) * vy / (1 + inv * (o[0] * o[0] + o[2] * o[2])); big = Math.max(big, jn);
          const vt = Math.hypot(vx, vz) || 1, jt = Math.min(.38 * jn, vt / (1 + inv * (o[1] * o[1] + .5 * (o[0] * o[0] + o[2] * o[2])))), J = [-vx / vt * jt, jn, -vz / vt * jt];
          v = v.map((x, i) => x + J[i]);
          w[0] += inv * (o[1] * J[2] - o[2] * J[1]); w[1] += inv * (o[2] * J[0] - o[0] * J[2]); w[2] += inv * (o[0] * J[1] - o[1] * J[0]);
        }
        if (deep) { p[1] += deep * .6; w = w.map(x => x * .988); const hs = Math.hypot(v[0], v[2]), hk = hs > .8 ? .8 / hs : .975; v[0] *= hk; v[2] *= hk; }
        if (big > .35 && (!hit.length || s / 240 - hit[hit.length - 1][0] > .05)) hit.push([s / 240, big]);
        if (p[1] < DS && (Math.hypot(p[0], p[2]) > .84 || p[2] > .3)) { ok = false; break; }
        if (s % 2 === 0) out.push([p[0], p[1], p[2], ...qq]);
        if (Math.hypot(...v) < .09 && Math.hypot(...w) < .5 && p[1] < h * 1.08) { if (++rest > 16) break; } else rest = 0;
      }
      if (!out.length) continue;
      const ups = AX.map(x => qr(qq, x)[1]), top = ups.indexOf(Math.max(...ups)), fin = ok && ups[top] > .985 && rest > 16 && hit.length > 1 && Math.abs(p[0]) < .46 && p[2] < .2 && p[2] > -.54;
      const cand = {out, hit, top, q: qq, p};
      if (fin) return finish({...cand, tr});
      if (!best || (ups[top] > .97 && ok)) best = cand;
    }
    return finish(best);
  }
  // posledné zlomky sekundy dorovná kocku presne na stenu
  function finish(c) {
    const u = qr(c.q, AX[c.top]), l = Math.hypot(u[0], u[2]), q1 = l > 1e-5 ? qn(qm(qa(-u[2] / l, 0, u[0] / l, Math.asin(clamp(l, 0, 1))), c.q)) : c.q;
    const p1 = [clamp(c.p[0], -.42, .42), DS / 2, clamp(c.p[2], -.5, .16)], n = c.out.length;
    for (let i = Math.max(0, n - 22); i < n; i++) { const t = (i - (n - 22)) / 21, e = c.out[i], s = slerp(e.slice(3), q1, t); c.out[i] = [mix(e[0], p1[0], t), mix(e[1], p1[1], t), mix(e[2], p1[2], t), ...s]; }
    return {...c, p: p1, q: q1};
  }
  // natočenie nálepiek: stena f sa dostane na os a a značka ostane čitateľná od teba
  function remap(f, top, q1) {
    const a = AX[f], b = AX[top], d = a[0] * b[0] + a[1] * b[1] + a[2] * b[2], x = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    let c = d > .5 ? I4 : d < -.5 ? qa(...UPV[f], Math.PI) : qa(...x, Math.PI / 2), best = c, bs = -9;
    for (let i = 0; i < 4; i++) { const k = qm(qa(...b, i * Math.PI / 2), c), s = -qr(qm(q1, k), UPV[f])[2]; if (s > bs) { bs = s; best = k; } }
    return best;
  }

  /* ---------- miesta pri stole ---------- */
  // miesta po obvode sú od seba rovnako ďaleko, vpredu ostáva medzera pre teba
  function angles(n) {
    const a0 = Math.max(70, 180 - (n - 1) * 27) * Math.PI / 180, S = 240, P = [];
    const at = r => { const e = edge(r), o = mix(.07, .15, Math.abs(e.nz)); return {x: e.x + e.nx * o, z: e.z + e.nz * o, nx: e.nx, nz: e.nz, o}; };
    if (n === 1) return [at(Math.PI)];
    let L = 0; for (let i = 0; i <= S; i++) { const p = at(a0 + (2 * Math.PI - 2 * a0) * i / S); if (i) L += Math.hypot(p.x - P[i - 1].x, p.z - P[i - 1].z); p.l = L; P.push(p); }
    return Array.from({length: n}, (_, i) => P.reduce((a, b) => Math.abs(b.l - L * i / (n - 1)) < Math.abs(a.l - L * i / (n - 1)) ? b : a));
  }
  const size = n => clamp((1.02 - (n - 5) * .036) * Math.pow(TA / 1.1, .45), .6, 1.1);
  const seat3 = (e, s) => [e.x, .15 + .27 * s, e.z];
  function seats(n) { const s = size(n); return angles(n).map(r => { const o = proj(seat3(r, s)), z = .175 * s * o.s / 21; return {x: o.x, y: o.y + 14 * z, s: z, far: r.z < 0}; }); }
  const deck3 = (i, n) => { if (n === 1) return {x: 0, z: .06, r: .06, k: 1.35}; // jediný balíček leží v strede
    const t = n > 1 ? -1 + 2 * i / (n - 1) : 0, sp = n < 3 ? .22 * (n - 1) : n === 3 ? .46 : .62; return {x: t * sp * (1 + (TA - 1.1) * .8), z: .66 - .09 * t * t, r: -t * .16}; };
  function deckSpots(list) { return list.map((c, i) => { const d = deck3(i, list.length), o = proj([d.x, .07, d.z]); return {c, x: o.x, y: o.y, r: -d.r * 57}; }); }
  const dieSpot = () => { const o = proj([0, .15, -.12]); return {x: o.x, y: o.y, s: DS * o.s * 1.25}; };

  /* ---------- kreslenie ---------- */
  function prog(vs, fs) {
    const p = gl.createProgram();
    for (const [t, s] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) { const h = gl.createShader(t); gl.shaderSource(h, s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(h) || 'shader'); gl.attachShader(p, h); }
    gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p) || 'link');
    const u = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); for (let i = 0; i < n; i++) { const x = gl.getActiveUniform(p, i).name.replace('[0]', ''); u[x] = gl.getUniformLocation(p, x); }
    return {p, u};
  }
  function mesh(m) {
    const a = gl.createVertexArray(); gl.bindVertexArray(a);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(m.v), gl.STATIC_DRAW);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array(m.ix), gl.STATIC_DRAW);
    [[3, 0], [3, 12], [2, 24], [1, 32]].forEach(([n, o], i) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 36, o); });
    gl.bindVertexArray(null); return {a, n: m.ix.length, tall: m.v.length};
  }
  function icons() {
    const c = document.createElement('canvas'), S = 256; c.width = S * 6; c.height = S; const x = c.getContext('2d');
    x.fillStyle = '#000'; x.fillRect(0, 0, c.width, S); x.fillStyle = x.strokeStyle = '#fff'; x.lineCap = 'round';
    const at = (i, f) => { x.save(); x.translate(i * S + S * .1, S * .1); x.scale(S * .8 / 24, S * .8 / 24); f(); x.restore(); };
    const circ = (a, b, r, fill) => { x.beginPath(); x.arc(a, b, r, 0, 7); fill ? x.fill() : x.stroke(); };
    at(0, () => { x.lineWidth = 2.4; circ(12, 12, 9.6); circ(12, 12, 5.4); circ(12, 12, 1.9, 1); });
    at(1, () => x.fill(new Path2D('M12 1.5c.7 5.6 4.9 9.8 10.5 10.5-5.6.7-9.8 4.9-10.5 10.5C11.3 16.9 7.1 12.7 1.5 12 7.1 11.3 11.3 7.1 12 1.5z')));
    at(2, () => { x.lineWidth = 2.4; circ(12, 12, 9.6); x.fill(new Path2D('M12 2.4a9.6 9.6 0 0 0 0 19.2z')); });
    at(3, () => { x.lineWidth = 2.8; x.stroke(new Path2D('M2.5 12c2.2-5 4.4-5 6.3 0s4.1 5 6.3 0 4.1-5 6.4 0')); });
    at(4, () => [4.8, 12, 19.2].forEach(a => circ(a, 12, 2.9, 1)));
    at(5, () => x.fill(new Path2D(TALK)));
    const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t); gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL, false);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, c); gl.generateMipmap(gl.TEXTURE_2D); const an = gl.getExtension('EXT_texture_filter_anisotropic'); if (an) gl.texParameterf(gl.TEXTURE_2D, an.TEXTURE_MAX_ANISOTROPY_EXT, 8);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    return t;
  }
  let icT = null, vao0 = null, LP = null, bgT = null, bgF = null, wallT = null, blank = null, bgS = '', bgAt = -9;
  const TALK = 'M4.2 3h9.6A2.7 2.7 0 0 1 16.500 5.700v4.600a2.700 2.700 0 0 1-2.700 2.700H8.200L4.400 16.200V13H4.200a2.700 2.700 0 0 1-2.700-2.700V5.700A2.700 2.700 0 0 1 4.200 3zM18.200 8.200h1.600a2.700 2.700 0 0 1 2.700 2.700v4.600a2.700 2.700 0 0 1-2.700 2.700h-.2v3.200l-3.800-3.200h-5.600a2.700 2.700 0 0 1-2.500-1.700l1.300-1.100h4.800a4.400 4.400 0 0 0 4.400-4.400z';
  function build() {
    for (const p of pls) p.ts = null;
    for (const k in sculptures) delete sculptures[k]; queue.length = waiting = 0; hire();
    P = {bg: prog(VBG, FBG), m: prog(VS, FS), s: prog(VSH, FSH), p: prog(VPT, FPT), c: prog(VBG, FCP)};
    G = {
      leg: mesh(lathe([[.0001, -.10], [.40, -.10], [.45, -.14], [.45, -.14], [.42, -.30], [.40, -.55], [.42, -.80], [.47, -.95], [.47, -.95], [.54, -.965], [.55, -1.0], [.55, -1.05]], 96)),
      can: mesh(lathe([[.0001, .196], [.046, .196], [.046, .2], [.051, .2], [.051, .194], [.062, .172], [.062, .172], [.062, .016], [.062, .016], [.05, 0], [.0001, 0]], 32)),
      bot: mesh(lathe([[.030, .205], [.034, .195], [.056, .155], [.060, .11], [.052, .07], [.060, .02], [.054, 0], [.0001, 0]], 28)), cap: mesh(lathe([[.0001, .285], [.009, .285], [.013, .25], [.030, .24], [.033, .235], [.033, .200], [.033, .200], [.0001, .2]], 24)),
      tor: mesh(lathe(Array.from({length: 11}, (_, i) => { const a = i / 10 * 6.2832; return [1 + .13 * Math.cos(-a), .13 * Math.sin(-a)]; }), 32)), bit: mesh(ball(1, 22, 14)),
      floor: mesh(lathe([[.0001, 0], [2.6, 0]], 64)), disc: mesh(lathe([[.0001, 0], [1, 0]], 40)), die: mesh(box(DS / 2, DS / 2, DS / 2, DS * .17, 16)), deck: mesh(box(.5, .5, .5, .035, 5)), ball: mesh(ball()), cube: mesh(box(.5, .5, .5, .06, 3)),
      limb: mesh(lathe(Array.from({length: 19}, (_, i) => { const a = Math.PI * i / 18, c = Math.cos(a); return [Math.max(1e-4, Math.pow(Math.sin(a), .55)), Math.sign(c) * Math.pow(Math.abs(c), .75)]; }), 28)),
      rod: mesh(lathe([[.0001, 1], [1, 1], [1, 1], [1, 0], [1, 0], [.0001, 0]], 28)),
      cyl: mesh(lathe([[.0001, .28], [.12, .28], [.12, .28], [.115, .27], [.106, .03], [.125, .024], [.185, .034], [.203, .028], [.203, .014], [.185, .008], [.0001, 0]])), band: mesh(lathe([[.112, .075], [.112, .075], [.111, .02]], 30)),
      cone: mesh(lathe([[.0001, .32], [.006, .315], [.115, 0], [.115, 0], [.0001, 0]], 28)),
      crown: mesh(lathe([[.13, .10], [.13, .10], [.112, 0], [.112, 0], [.104, 0], [.104, 0], [.12, .10], [.13, .10]], 60, (j, i) => i < 2 || i > 5 ? Math.abs(j % 12 / 6 - 1) * .11 - .035 : 0)),
      pot: mesh(lathe([[.0001, .17], [.14, .17], [.155, .155], [.16, .0], [.17, -.005], [.0001, -.01]], 30)),
      tc: mesh(lathe([[.0001, .34], [.028, .34], [.1, .03], [.1, .03], [.182, .028], [.19, .02], [.19, .004], [.18, 0], [.0001, 0]])), tcb: mesh(lathe([[.052, .245], [.052, .245], [.077, .13]], 28)),
      fpot: mesh(lathe([[.0001, .15], [.12, .15], [.12, .15], [.13, .19], [.145, .19], [.145, .15], [.145, .15], [.125, .145], [.095, 0], [.0001, 0]], 28)),
      egg: mesh(lathe([[.0001, .13], [.06, .118], [.11, .08], [.142, .02], [.15, -.05], [.15, -.05], [.14, -.05], [.12, .02]], 48, (j, i) => i > 3 && i < 7 ? Math.abs(j % 6 / 3 - 1) * .06 - .035 : 0)),
    };
    table(); icT = icons(); vao0 = gl.createVertexArray();
    shT = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, shT); gl.texImage2D(gl.TEXTURE_2D, 0, gl.DEPTH_COMPONENT24, 2048, 2048, 0, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, null);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE], [gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE], [gl.TEXTURE_COMPARE_FUNC, gl.LEQUAL]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    shF = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, shF); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, shT, 0); gl.drawBuffers([gl.NONE]); gl.readBuffer(gl.NONE); gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    bgT = gl.createTexture(); bgF = gl.createFramebuffer(); bgS = '';
    wallT = null; blank = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, blank); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 1, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array([60, 40, 34, 255]));
  }
  // časti, ktoré závisia od tvaru stola
  function table() {
    for (const m of [G.top, G.rim]) if (m) gl.deleteVertexArray(m.a);
    G.top = mesh(slab([[.0001, 0], [.3, 0], [.6, 0], [.972, 0]])); G.rim = mesh(slab([[.972, 0], [.989, -.004], [1.002, -.018], [1.008, -.045], [1.007, -.075], [.998, -.1], [.98, -.115], [.95, -.12], [.95, -.12], [.5, -.13]]));
    // svetlo: kolmý priemet zo smeru L
    const z = L, x = (() => { const v = [z[2], 0, -z[0]], l = Math.hypot(...v); return v.map(a => a / l); })(), y = [z[1] * x[2] - z[2] * x[1], z[2] * x[0] - z[0] * x[2], z[0] * x[1] - z[1] * x[0]], R = 1.85 * Math.max(1, TA / 1.2), Z = 4;
    LP = new Float32Array([x[0] / R, y[0] / R, -z[0] / Z, 0, x[1] / R, y[1] / R, -z[1] / Z, 0, x[2] / R, y[2] / R, -z[2] / Z, 0, 0, 0, 0, 1]);
  }
  // Štúdio PRD: tehlová stena, regály s kečupmi, neónová plechovka, tabuľa. Kreslí sa raz, keď sa štúdio prvý raz ukáže.
  // Súradnice sú rovnaké ako v scéne: x od -4.2 do 4.2, y od podlahy (-1.05) po 1.95.
  function wall() {
    const S = 320, c = document.createElement('canvas'), x = c.getContext('2d'), R = rng(77), X = v => (v + 4.2) * S, Y = v => (1.95 - v) * S; c.width = 8.4 * S; c.height = 3 * S;
    const rect = (a, b, w, h, f) => { x.fillStyle = f; x.fillRect(X(a), Y(b + h), w * S, h * S); }, rr = (a, b, w, h, r, f) => { x.beginPath(); const l = X(a), t = Y(b + h), W = w * S, H = h * S; r = Math.min(r * S, W / 2, H / 2); x.moveTo(l + r, t); x.arcTo(l + W, t, l + W, t + H, r); x.arcTo(l + W, t + H, l, t + H, r); x.arcTo(l, t + H, l, t, r); x.arcTo(l, t, l + W, t, r); x.closePath(); if (f) { x.fillStyle = f; x.fill(); } };
    const shade = (a, b, w, h, r) => { x.save(); x.shadowColor = 'rgba(0,0,0,.75)'; x.shadowBlur = .09 * S; x.shadowOffsetY = .05 * S; rr(a, b, w, h, r, '#120c0a'); x.restore(); };
    // tehly
    rect(-4.2, -1.05, 8.4, 3, '#3b2a24'); const bw = .285, bh = .1;
    for (let r = 0; r < 30; r++) for (let i = -1; i < 31; i++) {
      const a = -4.2 + i * bw + (r % 2) * bw / 2, b = -1.05 + r * bh, k = R(), l = 25 + 17 * R(), h = 13 + 9 * R();
      rr(a + .006, b + .006, bw - .013, bh - .013, .008, k > .93 ? `hsl(${h},28%,${l * .62}%)` : `hsl(${h},${38 + 14 * R()}%,${l}%)`);
      for (let j = 0; j < 5; j++) { x.fillStyle = R() > .5 ? 'rgba(255,214,170,.09)' : 'rgba(20,6,2,.16)'; x.fillRect(X(a + .015 + R() * (bw - .07)), Y(b + bh - .02 - R() * (bh - .045)), (.01 + R() * .05) * S, (.004 + R() * .014) * S); }
      x.fillStyle = 'rgba(255,225,190,.13)'; x.fillRect(X(a + .01), Y(b + bh - .009), (bw - .022) * S, 1.6);
    }
    // farebné svetlá: zľava fialové, sprava tyrkysové, v strede teplo od neónu
    const lamp = (a, b, r, col, mode) => { const g = x.createRadialGradient(X(a), Y(b), 0, X(a), Y(b), r * S); g.addColorStop(0, col); g.addColorStop(1, 'rgba(0,0,0,0)'); x.save(); x.globalCompositeOperation = mode; x.fillStyle = g; x.fillRect(0, 0, c.width, c.height); x.restore(); };
    x.save(); x.globalCompositeOperation = 'multiply'; x.fillStyle = '#8d8088'; x.fillRect(0, 0, c.width, c.height); x.restore();
    lamp(-3.1, .4, 1.8, 'rgba(150,50,230,.55)', 'color-dodge'); lamp(-3.1, .4, 2.0, 'rgba(105,25,180,.50)', 'screen'); lamp(3.1, .3, 1.8, 'rgba(0,190,190,.60)', 'screen'); lamp(0, .35, 1.5, 'rgba(255,170,70,.62)', 'color-dodge'); lamp(0, .35, 1.1, 'rgba(255,150,60,.25)', 'screen');
    // fľaše
    const KECH = [['#b3170f', '#f4efe6'], ['#c4231a', '#1f5f35'], ['#d9a21b', '#2f6b3a'], ['#8f1a12', '#f4efe6'], ['#e8dfcf', '#3a6ea5'], ['#5a1b14', '#e9e2d6'], ['#c4231a', '#f4efe6'], ['#d8531f', '#1c1a1a']];
    const bottle = (a, b, h, w, [col, cap]) => {
      const g = x.createLinearGradient(X(a), 0, X(a + w), 0); g.addColorStop(0, 'rgba(0,0,0,.55)'); g.addColorStop(.28, 'rgba(255,255,255,.30)'); g.addColorStop(.42, 'rgba(255,255,255,0)'); g.addColorStop(1, 'rgba(0,0,0,.5)');
      const p = () => { rr(a, b, w, h * .66, .022); x.fill(); x.beginPath(); x.moveTo(X(a + w * .04), Y(b + h * .60)); x.lineTo(X(a + w * .30), Y(b + h * .80)); x.lineTo(X(a + w * .70), Y(b + h * .80)); x.lineTo(X(a + w * .96), Y(b + h * .60)); x.fill(); };
      x.fillStyle = col; p(); rr(a + w * .08, b + h * .17, w * .84, h * .30, .01, '#f1e8d6'); rr(a + w * .2, b + h * .25, w * .6, h * .07, .004, col); rr(a + w * .28, b + h * .37, w * .44, h * .035, .002, '#3a2a22');
      rr(a + w * .27, b + h * .78, w * .46, h * .2, .012, cap); x.fillStyle = g; p(); rr(a + w * .27, b + h * .78, w * .46, h * .2, .012, g);
    };
    const row = (a, e, b, big = 1) => { for (let q = a + .02; q < e - .1;) { const w = (.075 + R() * .035) * big, h = (.22 + R() * .11) * big; if (R() > .12) bottle(q, b, h, w, KECH[R() * KECH.length | 0]); q += w + .008 + R() * .035; } };
    const board = (a, b, w, d = .035) => { x.save(); x.shadowColor = 'rgba(0,0,0,.8)'; x.shadowBlur = .07 * S; x.shadowOffsetY = .06 * S; rect(a, b, w, d, '#3a261c'); x.restore(); rect(a, b + d - .008, w, .008, '#7b563d'); };
    // zelené závesy
    const vine = (a, b, len, n, w) => { for (let i = 0; i < n; i++) { const q = i / n, xx = a + (R() - .5) * w * (1.1 - q * .5), yy = b - q * len + (R() - .5) * .05; x.save(); x.translate(X(xx), Y(yy)); x.rotate((R() - .5) * 2.4 + 1.5); x.fillStyle = `hsl(${105 + R() * 35},${30 + R() * 22}%,${13 + R() * 22}%)`; x.beginPath(); x.ellipse(0, 0, (.030 + R() * .022) * S, .013 * S, 0, 0, 7); x.fill(); x.restore(); } };
    // ľavý regál: tmavá skriňa s policami
    shade(-2.45, -1.05, 1.72, 2.65, .01); rect(-2.45, -1.05, 1.72, 2.65, '#17110f'); for (const b of [-.42, .20, .82]) { x.save(); const g = x.createLinearGradient(0, Y(b + .58), 0, Y(b)); g.addColorStop(0, 'rgba(255,190,120,.10)'); g.addColorStop(1, 'rgba(255,170,90,.26)'); x.fillStyle = g; x.fillRect(X(-2.40), Y(b + .58), 1.62 * S, .58 * S); x.restore(); row(-2.36, -.82, b + .03, 1.25); rect(-2.45, b, 1.72, .035, '#33231b'); rect(-2.45, b + .027, 1.72, .008, '#6e4c37'); }
    row(-2.36, -.82, -1.0, 1.3); rect(-2.47, -1.05, .05, 2.67, '#2b1d17'); rect(-.77, -1.05, .05, 2.67, '#2b1d17'); rect(-1.62, -1.05, .035, 2.62, '#241812'); rect(-2.47, 1.57, 1.75, .05, '#3a271d');
    vine(-2.3, 1.7, .75, 90, .22); vine(-.74, 1.75, 1.35, 150, .2);
    // pravé police
    for (const [a, b, w] of [[.74, .32, 1.70], [.74, -.20, 1.70], [.74, -.72, 1.70]]) { row(a + .03, a + w, b + .035, 1.2); board(a, b, w); }
    for (const a of [.78, 2.36]) rect(a, -1.05, .035, 1.62, '#181211');
    // domček a kniha
    rr(1.60, .355, .20, .15, .005, '#b98a55'); x.fillStyle = '#7a4a28'; x.beginPath(); x.moveTo(X(1.57), Y(.50)); x.lineTo(X(1.70), Y(.61)); x.lineTo(X(1.83), Y(.50)); x.fill(); rr(1.67, .355, .06, .08, .03, '#2a1a10'); rr(1.12, .355, .19, .24, .006, '#e3b62c'); rr(1.15, .41, .13, .09, .004, '#7a1f16');
    vine(.72, 1.75, 1.0, 110, .17); vine(2.5, 1.3, 1.5, 90, .16);
    // koniec nudy
    x.save(); x.translate(X(1.62), Y(.88)); x.rotate(.07); x.shadowColor = 'rgba(0,0,0,.7)'; x.shadowBlur = .08 * S; x.shadowOffsetY = .04 * S; const w = 1.16 * S, h = .40 * S, box = (i, r, f) => { x.fillStyle = f; x.beginPath(); const l = -w / 2 + i, t = -h / 2 + i, W = w - 2 * i, H = h - 2 * i; x.moveTo(l + r, t); x.arcTo(l + W, t, l + W, t + H, r); x.arcTo(l + W, t + H, l, t + H, r); x.arcTo(l, t + H, l, t, r); x.arcTo(l, t, l + W, t, r); x.fill(); };
    box(0, 26, '#f3f1ec'); x.shadowColor = 'transparent'; box(7, 21, '#17181a'); box(15, 16, '#f3f1ec'); x.fillStyle = '#17181a'; x.font = `700 ${.27 * S}px "Familjen Grotesk",sans-serif`; x.textAlign = 'center'; x.textBaseline = 'middle'; x.fillText('NUDA', 0, .012 * S); x.strokeStyle = '#cf2318'; x.lineWidth = .055 * S; x.beginPath(); x.moveTo(-w / 2 + 24, h / 2 - 24); x.lineTo(w / 2 - 24, -h / 2 + 24); x.stroke(); x.restore();
    // modrý plagát
    x.save(); x.shadowColor = 'rgba(0,0,0,.6)'; x.shadowBlur = 20; rr(2.78, .20, .56, .74, .01, '#173a86'); x.restore(); x.fillStyle = '#dfe9ff'; x.font = `700 ${.20 * S}px "Familjen Grotesk",sans-serif`; x.textAlign = 'center'; x.fillText('ALE', X(3.06), Y(.62)); x.fillText('ČO?', X(3.06), Y(.40));
    // veľká rastlina vpravo
    for (let i = 0; i < 260; i++) { const a = R() * Math.PI, r = Math.sqrt(R()) * .85, xx = 3.15 + Math.cos(a) * r * .8, yy = -.75 + Math.sin(a) * r * 1.55; x.save(); x.translate(X(xx), Y(yy)); x.rotate(-a + (R() - .5)); x.fillStyle = `hsl(${150 + R() * 28},${34 + R() * 22}%,${7 + R() * 19}%)`; x.beginPath(); x.ellipse(0, 0, (.07 + R() * .05) * S, (.022 + R() * .014) * S, 0, 0, 7); x.fill(); x.restore(); }
    // neónová plechovka
    const can = () => { x.beginPath(); const p = [[-.30, 1.02], [.30, 1.02], [.42, .89], [.42, -.62], [.31, -.75], [-.31, -.75], [-.42, -.62], [-.42, .89]]; p.forEach(([a, b], i) => x[i ? 'lineTo' : 'moveTo'](X(a), Y(b))); x.closePath(); x.moveTo(X(-.42), Y(.89)); x.lineTo(X(.42), Y(.89)); x.moveTo(X(-.42), Y(-.62)); x.lineTo(X(.42), Y(-.62)); };
    x.save(); x.lineJoin = x.lineCap = 'round';
    const glow = f => { for (const [lw, blur, col, sh] of [[.05, .30, '#ff9d3c', '#ff8a1e'], [.036, .12, '#ffd9a0', '#ffb45a'], [.022, .03, '#fffdf4', '#ffe9c4']]) { x.lineWidth = lw * S; x.strokeStyle = col; x.shadowColor = sh; x.shadowBlur = blur * S; f(); } };
    glow(() => { can(); x.stroke(); }); x.translate(X(0), Y(.34)); x.rotate(Math.PI / 2); x.font = `700 ${.54 * S}px "Familjen Grotesk",sans-serif`; x.textAlign = 'center'; x.textBaseline = 'middle'; glow(() => x.strokeText('PRD', 0, .03 * S)); x.restore();
    lamp(-2.7, .4, 1.4, 'rgba(120,30,200,.22)', 'screen'); lamp(3.0, -.1, 1.4, 'rgba(0,150,140,.16)', 'screen');
    const T = gl.createTexture(); gl.activeTexture(gl.TEXTURE3); gl.bindTexture(gl.TEXTURE_2D, T); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, c);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.MIRRORED_REPEAT], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    return T;
  }

  /* ---------- postavy ---------- */
  const sst = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
  const SKIN = ['#F4CDAE', '#E3A982', '#BC7F55', '#8E5A3C', '#F7DAC2', '#6B4430'].map(lin), HC = {k: lin('#2A2322'), b: lin('#5B3621'), o: lin('#B5562B'), y: lin('#DDAE5C'), g: lin('#A9A8AC'), r: lin('#C94F7C'), m: lin('#3C6FA8')};
  const HATS = ['Bez klobúka', 'Cylinder', 'Párty čiapka', 'Koruna', 'Hrniec', 'Dopravný kužeľ', 'Kaktus', 'Škrupina'], HTOP = [0, .28, .32, .1, .19, .34, .36, .12];
  const INK = lin('#1D1D1B'), WHT = lin('#F3EFE6'), ORG = lin('#E8682A'), YEL = lin('#F5C518'), RED = lin('#D2321E'), GRN = lin('#3F8F4F'), STEEL = lin('#8D9BA3'), TERRA = lin('#B5613A'), GOLD = lin('#E9B63A');
  let list = []; const Z3 = [0, 0, 0];
  const put = (m, M, col, o) => list.push({m, M, c: col, k: 0, g: .3, e: 0, a: null, b: null, sh: true, ...o});
  // mäkký tieň tesne nad plochou
  const blob = (x, y, z, rx, rz, a, r = 0) => put(G.disc, trs([x, y, z], qe(r), [rx, 1, rz]), WHT, {k: 7, sh: false, bl: true, a: [a, 0, 0, 0]});
  // rameno od bodu a po bod b
  const limb = (a, b, r, col, o) => { const d = [b[0] - a[0], b[1] - a[1], b[2] - a[2]], l = Math.hypot(...d) || 1, s = Math.hypot(d[0], d[2]); put(G.limb, trs([(a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2], s > 1e-5 ? qa(d[2] / s, 0, -d[0] / s, Math.acos(clamp(d[1] / l, -1, 1))) : I4, [r, l / 2 + r * .6, r]), col, o); };
  const off = (p, q0, v) => { const r = qr(q0, v); return [p[0] + r[0], p[1] + r[1], p[2] + r[2]]; };
  function hat(h, p, qq, s) {
    const M = (v, sc = 1) => trs(off(p, qq, v.map(x => x * s)), qq, typeof sc === 'number' ? sc * s : sc.map(x => x * s));
    if (h === 1) { put(G.cyl, M([0, 0, 0]), INK, {g: .55}); put(G.band, M([0, 0, 0]), RED); }
    if (h === 2) { put(G.cone, M([0, -.01, 0]), YEL, {g: .4}); put(G.ball, M([0, .32, 0], .032), RED); [[.06, .11, .062], [-.05, .17, .05], [.01, .06, .1]].forEach(d => put(G.ball, M(d, .018), RED, {sh: false})); }
    if (h === 3) { put(G.crown, M([0, .005, 0]), GOLD, {g: .95, e: .05}); for (let i = 0; i < 5; i++) { const a = i * 1.257 + .3; put(G.ball, M([Math.sin(a) * .123, .045, Math.cos(a) * .123], .018), i % 2 ? RED : lin('#2e5fd6'), {g: 1, sh: false}); } }
    if (h === 4) { put(G.pot, M([0, -.02, 0]), STEEL, {g: .95}); put(G.cube, M([.24, .09, 0], [.19, .025, .045]), INK, {g: .5}); }
    if (h === 5) { put(G.tc, M([0, 0, 0]), ORG, {g: .4}); put(G.tcb, M([0, 0, 0], [1.03, 1, 1.03]), WHT); }
    if (h === 6) { put(G.fpot, M([0, -.02, 0]), TERRA, {g: .15}); put(G.ball, M([0, .22, 0], [.07, .13, .07]), GRN); put(G.ball, M([.085, .23, 0], [.03, .055, .03]), GRN); put(G.ball, M([0, .35, .02], .025), lin('#E77BA5')); }
    if (h === 7) put(G.egg, M([0, .035, 0], 1.1), WHT, {g: .2});
  }
  function duck(p, qq, s) {
    const M = (v, sc) => trs(off(p, qq, v.map(x => x * s)), qq, typeof sc === 'number' ? sc * s : sc.map(x => x * s));
    put(G.ball, M([0, .055, 0], [.085, .06, .105]), YEL, {g: .8}); put(G.ball, M([0, .15, .05], .06), YEL, {g: .8}); put(G.ball, M([0, .085, -.1], [.03, .035, .04]), YEL, {g: .8});
    put(G.ball, M([0, .14, .115], [.032, .013, .034]), ORG, {g: .6, sh: false}); for (const x of [-1, 1]) put(G.ball, M([x * .028, .172, .096], .0115), INK, {g: 1, sh: false});
  }

  // sochy počíta vlákno na pozadí z toho istého súboru, aby hra nesekala; keď nejde, počíta ich hra sama po kúskoch
  const sculptures = {}, queue = []; let helper = null, waiting = 0, LOD = 1.25;
  const sc = key => { key = LOD + '/' + key; const m = sculptures[key]; if (m) return m === 1 ? null : m; sculptures[key] = 1; waiting++; if (helper) helper.postMessage(key); else queue.push(key); return null; };
  const done = (key, m) => { if (sculptures[key] !== 1) return; waiting--; sculptures[key] = mesh(m); dirty = true; };
  function hire() {
    if (helper || typeof Worker === 'undefined') return;
    try {
      helper = new Worker('scena.js'); helper.onmessage = e => { if (gl) done(e.data.key, e.data); };
      helper.onerror = () => { helper = null; for (const k in sculptures) if (sculptures[k] === 1) queue.push(k); };
    } catch (e) { helper = null; }
  }
  const CURL = Array.from({length: 46}, (_, i) => { const y = 1 - (i + .5) / 46 * 1.42, r = Math.sqrt(1 - y * y), a = i * 2.39996; return [r * Math.cos(a), y, r * Math.sin(a), .17 + .05 * Math.sin(i * 7.7)]; });
  /* ---------- postavičky: kockáči ---------- */
  // [pleť, vlasy, účes 0 bez 1 krátke 2 vlna 3 mikádo 4 kučery 5 drdol 6 dlhé, 1 fúzy / 2 brada, okuliare, vzor tela]
  const TOYS = [[0, 'b', 2, 0, 0, 1], [1, 'k', 3, 0, 0, 0], [3, 'k', 4, 0, 0, 3], [4, 'o', 5, 0, 1, 2], [2, 'k', 1, 2, 1, 4], [0, 'y', 6, 0, 0, 3], [1, 'b', 4, 0, 1, 1], [5, 'k', 0, 2, 0, 4], [4, 'g', 1, 1, 0, 4], [2, 'b', 5, 0, 0, 0], [5, 'k', 2, 0, 1, 2], [0, 'o', 1, 2, 0, 0], [2, 'k', 2, 1, 0, 1], [4, 'g', 0, 1, 1, 3], [3, 'k', 6, 0, 0, 2]];
  const HR = .135; // polovica šírky hlavy
  const rbx = (x, y, z, a, b, c, r) => { x = Math.abs(x) - a + r; y = Math.abs(y) - b + r; z = Math.abs(z) - c + r; return Math.hypot(Math.max(x, 0), Math.max(y, 0), Math.max(z, 0)) + Math.min(Math.max(x, y, z), 0) - r; };
  const armT = (x, y, z) => { const a = Math.abs(x), u = cpT(a, y, z, .118, -.075, 0, .180, -.185, .075), v = cpT(a, y, z, .180, -.185, .075, .118, -.200, .195); return {t: v > 0 ? .5 + .5 * v : .5 * u, d: smn(cpl(a, y, z, .118, -.075, 0, .180, -.185, .075, .041, .037), cpl(a, y, z, .180, -.185, .075, .118, -.200, .195, .037, .036), .03)}; };
  const palm = (x, y, z) => { const a = Math.abs(x); return smn(rbx(a - .115, y + .2065, z - .238, .040, .038, .050, .026), cpl(a, y, z, .090, -.205, .225, .070, -.200, .252, .017, .016), .010); };
  function toyHair(h) {
    const cap = (x, y, z, o, f, s, k) => smx(rbx(x, y, z, .135 + o, .128 + o, .125 + o, .056 + o * .6), (z > .055 ? f : z > -.02 ? mix(s, f, (z + .02) / .075) : mix(k, s, clamp((z + .12) / .10, 0, 1))) - y, .012), open = (d, x, y, z, w) => smx(d, -rbx(x, y + .10, z - .14, w, .165, .115, .03), .012);
    return [null, (x, y, z) => smn(cap(x, y, z, .017, .072, .020, -.075), rbx(x + .02, y - .083, z - .115, .098, .022, .032, .018), .012),
      (x, y, z) => smn(cap(x, y, z, .015, .086, .025, -.075), rbx(x, y - .150, z - .055 - .12 * (y - .15), .112, .040, .078, .030), .016),
      (x, y, z) => open(rbx(x, y - .010, z + .010, .160, .152, .146, .062), x, y, z, .112),
      (x, y, z) => { let d = rbx(x, y - .055, z + .018, .150, .115, .125, .07); for (const c of CURL) d = smn(d, Math.hypot(x - c[0] * .158, y - .035 - c[1] * .140, z + .018 - c[2] * .150) - .046, .014); return open(d, x, y, z, .118); },
      (x, y, z) => Math.min(cap(x, y, z, .015, .080, .020, -.080), rbx(x, y - .188, z + .025, .056, .046, .056, .028)),
      (x, y, z) => Math.min(cap(x, y, z, .015, .080, .010, -.080), rbx(Math.abs(x) - .186, y + .030, z + .030, .038, .088, .044, .030), rbx(Math.abs(x) - .160, y - .042, z + .030, .022, .018, .024, .010))][h];
  }
  const toyBody = (x, y, z) => { const w = mix(.146, .112, clamp((y + .50) / .50, 0, 1)); return smn(rbx(x, y + .245, z, w, .265, .096, .045) * .96, smx(Math.hypot(x, z) - .052, Math.abs(y - .030) - .03, .008), .008); };
  const toyHead = (x, y, z) => rbx(x, y, z, .135, .128, .125, .056);
  // kľúč = podrobnosť / časť: B telo, A ruky, H hlava a R vlasy s číslom účesu
  function carve(key) {
    const [lod, k] = key.split('/'), q = +lod, hr = toyHair(+k[1] || 0), arms = (x, y, z) => Math.min(armT(x, y, z).d, palm(x, y, z));
    if (k[0] === 'B') return sculpt(toyBody, [-.20, -.56, -.20], [.20, .10, .20], .0125, (x, y, z) => Math.min(toyBody(x, y, z), armT(x, y, z).d + .012), 0, q);
    if (k[0] === 'H') return sculpt(toyHead, [-.18, -.18, -.18], [.18, .18, .18], .0105, (x, y, z) => Math.min(toyHead(x, y, z), hr ? hr(x, y, z) + .004 : 9, y + HR + .012), 0, q);
    if (k[0] === 'A') return sculpt(arms, [-.26, -.27, -.07], [.26, -.02, .31], .0085, arms, (x, y, z) => { const a = armT(x, y, z), hd = palm(x, y, z) < a.d + .001; return [hd ? 1 : sst(.02, 1, a.t), hd ? 1 : .5]; }, q);
    return sculpt(hr, [-.25, -.18, -.23], [.25, .27, .22], .0095, (x, y, z) => Math.min(hr(x, y, z), toyHead(x, y, z) + .006), 0, q);
  }
  function plaything(p, i, X) {
    const {t, s, b, bq, W, out, mouth, ty, fall} = X, f = TOYS[p.look % TOYS.length], [si, hci, h0, fh, gls, pat] = f, h = p.hat && (h0 === 5 || h0 === 4 || h0 === 2) ? 1 : h0, act = p.id === actId, arm0 = p.arm || 0, R = HR * s, hy = .172;
    let M = [sc('B'), sc('H' + h), sc('A'), h ? sc('R' + h) : 0]; if (M.includes(null)) { if (!p.ts) { if (p.born > 0) p.born = t; return; } M = p.ts; } else p.ts = M;
    const bn = act && !roll && !group ? Math.abs(Math.sin(t * 3.2)) * .018 : 0, jy = still ? 0 : arm0 * .05 * Math.abs(Math.sin(t * 9 + i * 1.3)) + bn, sq = 1 + (still ? 0 : .008 * Math.sin(t * 2.1 + p.ph) - .06 * p.kick - .3 * bn), sw = 1 / Math.sqrt(sq);
    const sway = still ? 0 : .03 * Math.sin(t * .9 + p.ph) + .10 * arm0 * Math.sin(t * 9 + i) + p.kick * .06, yb = p.h3[1] - .175 * s + b[1] + jy, bq1 = qm(bq, qa(0, 0, 1, sway)), seat = [b[0], yb - .53 * s, b[2]], up1 = v => off(seat, bq1, [v[0] * s * sw, (v[1] + .53) * s * sq, v[2] * s * sw]), bp = up1([0, 0, 0]), sv = [s * sw, s * sq, s * sw];
    const skin = SKIN[si].map((x, j) => x * [1, .92, .85][j]), hc = HC[hci], cl = p.c, K = (prt, o) => ({k: 24, f: [0, fh, prt, h], g: .1, h: CREAM, ...o}), bl = ((t * .9 + p.ph * 3) % 4.3) < .12 ? .06 : act || roll ? 1.04 : .92, grin = Math.max(mouth, arm0 * .9, (hash(p.id + 'g') + p.look) % 3 === 0 ? .34 : 0);
    const A = [p.tom, p.sot, bl, grin], B = [(p.ph % 2) - 1, act || roll ? .035 : 0, p.gx || 0, p.gy || 0], hc0 = up1([0, hy, 0]), hq = qm(qe(p.ya, p.pi * .7 - .02 - p.kick * .4), qa(0, 0, 1, sway * 1.6 + flo * .1 * Math.sin(t * .7 + i)));
    put(M[0], trs(bp, bq1, sv), cl, K(1, {a: [pat, 0, 0, 0]}));
    const H3 = v => off(hc0, hq, v.map(x => x * R)); put(M[1], trs(hc0, hq, s), skin, K(0, {a: A, b: B, h: hc}));
    if (M[3]) put(M[3], trs(hc0, hq, s), hc, K(3));
    // ruky
    const tl = (b[1] - bp[1]) / s, z0 = (p.off + .125) / s - .226, cheer = arm0 * (.19 + .04 * Math.sin(t * 13 + i * 2)), tap = act && !talking && !roll ? .03 * Math.max(0, Math.sin(t * 7)) * Math.max(0, Math.sin(t * .8)) : 0, say = act && talking ? .09 + .05 * Math.sin(t * 5) : 0, y0 = tl + .2445, ha = [say * .4 + cheer * .3, y0 + (cheer + tap + say) / s, z0 - say * .3], hb = [-cheer * .3, y0 + cheer / s, z0];
    put(M[2], trs(bp, bq, s), cl.map(x => x * .94), K(2, {h: skin, ha, hb}));
    if (flo < .3 && !fall) for (const x of [-1, 1]) { const o1 = x > 0 ? ha : hb, q = off(bp, bq, [(x * .115 + o1[0]) * s, 0, (.232 + o1[2]) * s]); blob(q[0], .0035 + ty, q[2], .09 * s, .09 * s, .55 * clamp(1 - (o1[1] - y0) * 9, 0, 1)); }
    // stolička a nohy
    const sy = yb - jy - .53 * s, wood = lin('#7A5230'); put(G.rod, trs([b[0], sy - .035, b[2]], I4, [.185 * s, .035, .185 * s]), CREAM, {g: .3}); put(G.rod, trs([b[0], sy - .068, b[2]], I4, [.193 * s, .030, .193 * s]), wood, {g: .4});
    if (p.p3[2] > -.45) {
      for (let j = 0; j < 4; j++) { const a = out + .785 + j * 1.5708; limb([b[0] + Math.sin(a) * .13 * s, sy - .06, b[2] + Math.cos(a) * .13 * s], [b[0] + Math.sin(a) * .20 * s, FLOOR + b[1], b[2] + Math.cos(a) * .20 * s], .017, wood, {g: .01}); }
      for (const x of [-1, 1]) { const sg = still ? 0 : .03 * Math.sin(t * 2.6 + p.ph + x * 1.5), c = p.c.map(v => v * .42), kn = W(x * .085 * s, sy + .045 * s, .24 * s), ft = W(x * .09 * s, sy - .13 * s, (.27 + sg) * s); limb(W(x * .075 * s, sy + .05 * s, .03), kn, .052 * s, c, {g: .5}); limb(kn, ft, .050 * s, c, {g: .5}); put(G.ball, trs([ft[0], ft[1] - .01 * s, ft[2]], bq, [.058 * s, .044 * s, .078 * s]), CREAM, {g: .4}); }
    }
    if (gls) { const ex = .38, ey = .04, r = .235, zf = .955, gm = {g: .7, sh: false}; for (const x of [-1, 1]) { put(G.tor, trs(H3([x * ex, ey, zf]), qm(hq, qa(1, 0, 0, Math.PI / 2)), [r * R, r * R, r * R]), INK, gm); } limb(H3([-(ex - r), ey + .03, zf + .03]), H3([ex - r, ey + .03, zf + .03]), .026 * R, INK, gm); }
    const cap = p.hat ? (h ? .10 : 0) : [0, .1, .40, .12, .25, .8, .1][h], crown = H3([0, .90 + cap, 0]), hS = s * .88; hat(p.hat, crown, hq, hS);
    for (let j = 0; j < p.ducks; j++) duck([crown[0] + Math.sin(t * 2.2 + j) * .008 * j, crown[1] + (HTOP[p.hat] + .02) * hS + j * .18 * s, crown[2]], qe(p.ya * .5 + j * .5, 0, .05 * Math.sin(t * 2.4 + j)), s * .86);
  }

  function sampleRoll(t) { // t od začiatku hodu
    const r = roll, up = r.up;
    if (t < up) { const e = t / up, s = e * e; const a = 14 * s * up + r.y0 * 0; return {p: [mix(r.from[0], r.s.out[0][0], e), mix(r.from[1], 3.3, s), mix(r.from[2], r.s.out[0][2], e)], q: qn(qm(qe(a, a * 1.3, 0), r.qf)), c: false}; }
    const f = Math.min(r.s.out.length - 1, (t - up) * 120), i = Math.floor(f), a = r.s.out[i], b = r.s.out[Math.min(i + 1, r.s.out.length - 1)], k = f - i;
    return {p: [0, 1, 2].map(j => mix(a[j], b[j], k)), q: qm(slerp(a.slice(3), b.slice(3), k), r.C), c: true};
  }
  function hop(r, ph) { // nadskočenie vecí po rane, čím ďalej od stredu, tým neskôr
    let y = 0; for (const h of hits) { const t = now - h.t - r * .07; if (t > 0 && t < 1.2) y += h.a * Math.abs(Math.sin(t * 9 + ph * 0)) * Math.exp(-t * 4.5); } return y;
  }

  function step(dt) {
    const T1 = now;
    // kocka
    if (roll) {
      const t = T1 - roll.t, dur = roll.up + roll.s.out.length / 120, s = sampleRoll(t); die = {p: s.p, q: s.q};
      while (roll.hi < roll.s.hit.length && t > roll.up + roll.s.hit[roll.hi][0]) {
        const f = roll.s.hit[roll.hi][1], first = roll.hi === 0; roll.hi++;
        if (first) { const pw = .35 + roll.power * .65; hits.push({t: T1, a: .05 + .22 * roll.power}); shake = .25 + pw * .9; if (roll.power > .8) { scars.push([s.p[0], s.p[2], (roll.seed * 1.7) % 6.28, .3 + .2 * roll.power]); scars = scars.slice(-6); burst([s.p[0], .05, s.p[2]], [lin('#8a5a2c'), lin('#C99A64')], 22, 1.7); } ev.slam && ev.slam(pw); }
        else ev.hit && ev.hit(Math.min(1, f / 3));
      }
      if (t >= dur) { die = {p: roll.s.p, q: qm(roll.s.q, roll.C)}; roll = null; }
    }
    hits = hits.filter(h => T1 - h.t < 1.5);
    const e = (a, b, sp) => a + (b - a) * (1 - Math.exp(-dt * sp));
    gold = e(gold, goldTo, 5); shake = Math.max(0, shake - dt * 1.9); flash = Math.max(0, flash - dt * 4); flo = e(flo, w1 === 4 && frontR() > 1 ? 1 : 0, w1 === 4 ? 1.8 : 6);
    const PR = w1 === 0 || w1 === 1 || w1 === 6 || w1 === 4; propS = e(propS, PR && frontR() > 3 ? 1 : 0, PR ? 3 : 14);
    zoom = e(zoom, roll ? 1.1 : 1 + charge * .13, 4);
    view.x = e(view.x, goal.x, 9); view.y = e(view.y, goal.y, 9); view.k = e(view.k, goal.k, 9);
    // hráči: kam sa pozerajú
    const act = pls.find(p => p.id === actId), n = pls.length;
    for (const p of pls) {
      const h = p.h3; let to;
      if (roll || charge > .05) to = die.p; else if (group) to = [EYE[0] + .6 * Math.sin(T1 * .3 + p.ph), EYE[1], EYE[2]]; else if (p === act) to = talking ? EYE : die.p; else if (act) to = act.h3; else to = [EYE[0] * .8, EYE[1] * .8, EYE[2] * .8];
      if (p.dizzy > T1) to = [h[0] + Math.sin(T1 * 9), h[1] + .3 * Math.cos(T1 * 7), h[2] + 1];
      const dx = to[0] - h[0], dy = to[1] - h[1], dz = to[2] - h[2]; let ya = Math.atan2(dx, dz), pi = -Math.atan2(dy, Math.hypot(dx, dz));
      // hlava sa nevytočí viac, než aby bolo vidno tvár
      ya = clamp(Math.atan2(Math.sin(ya), Math.cos(ya)), -1.15, 1.15); { const a = Math.atan2(dx, dz) - p.ya; p.gx = e(p.gx || 0, clamp(Math.atan2(Math.sin(a), Math.cos(a)) * 1.3, -1, 1), 14); p.gy = e(p.gy || 0, clamp((p.pi - pi) * 1.3, -1, 1), 14); } p.ya = e(p.ya, ya, 7); p.pi = e(p.pi, clamp(pi, -.6, .45), 7);
      p.tom = Math.max(0, p.tom - dt * .035); p.sot = Math.max(0, p.sot - dt * .05); p.kick = e(p.kick, 0, 5); p.arm = e(p.arm || 0, roll || charge > .35 ? 1 : 0, 7);
    }
    void n; const sp = act && !group ? act.h3 : [Math.sin(T1 * .7) * .9, 0, -.6 + .3 * Math.cos(T1 * .5)]; spot = spot.map((x, i) => e(x, sp[i], 3));
    // lietajúce veci
    for (const f of fx) if (!f.hit && T1 - f.t >= f.d) { f.hit = true; land(f); } fx = fx.filter(f => !f.hit);
    for (const b of bits) { b.v[1] -= (w1 === 4 ? .4 : 4.2) * dt; const dr = Math.exp(-dt * b.dr); b.v = b.v.map(x => x * dr); b.p = b.p.map((x, i) => x + b.v[i] * dt); b.a += dt * b.w; if (b.p[1] < .01 && inT(b.p[0], b.p[2]) && b.v[1] < 0) { b.p[1] = .01; b.v = [0, 0, 0]; b.w = 0; } }
    bits = bits.filter(b => T1 < b.end);
  }
  function burst(p, cols, n, sp, up = 1, life = 1.7) { for (let i = 0; i < n; i++) { const a = Math.random() * 6.28, r = Math.random() * sp; bits.push({p: [...p], v: [Math.cos(a) * r, (.5 + Math.random()) * sp * up, Math.sin(a) * r], c: cols[i % cols.length], a: Math.random() * 6, w: 6 + Math.random() * 12, dr: up > 1.1 ? 2.2 : .8, s: .018 + Math.random() * .022, flat: up > 1.1, end: now + life + Math.random()}); } bits = bits.slice(-160); }
  function land(f) {
    if (!f.to) { ev.mine && ev.mine(f.k); if (f.k === 1) burst([0, D * ST * .62, D * CT * .62], [RED, YEL, CAT.hlbka, CAT.ulet, CAT.kto], 50, 1.1, 1.2, 1.4); return; }
    const p = pls.find(x => x.id === f.to); if (!p) return; const h = p.h3; p.kick = 1;
    if (f.k === 0) { p.tom = Math.min(1, p.tom + .62); burst(h, [RED, lin('#E8512F')], 14, 1.1, 1, .5); }
    if (f.k === 1) burst([h[0], h[1] + .25, h[2]], [RED, YEL, CAT.hlbka, CAT.ulet, CAT.kto], 46, 1.3, 1.6, 1.6);
    if (f.k === 2) { p.ducks++; if (p.ducks > 5) { p.ducks = 0; burst([h[0], h[1] + .5, h[2]], [YEL], 30, 1.4, 1.5, 1.4); } }
    ev.land && ev.land(f.k);
  }
  const frontR = () => { const t = now - wT; return t > 1.5 ? 99 : .05 + 11 * Math.pow(clamp(t / 1.35, 0, 1), 1.8); };

  function scene() {
    list = []; const t = now, sway = w1 === 1 ? 1 : 0, bob = (s, a = .03) => a * flo * Math.sin(t * .9 + s) + sway * .012 * Math.sin(t * 1.1 + s);
    const tq = qe(0, flo * .03 * Math.sin(t * .5), flo * .035 * Math.sin(t * .4)), ty = hop(0, 0) * .16 + bob(0, .02);
    put(G.floor, trs([0, FLOOR, 0], I4, [Math.max(1, TA / 1.1), 1, 1]), WHT, {k: 6, sh: false}); put(G.top, trs([0, ty, 0], tq), WHT, {k: 1}); put(G.rim, trs([0, ty, 0], tq), lin('#6d4327'), {k: 2, g: .5}); put(G.leg, trs([0, ty, 0], tq, [TA * .92, 1, .84]), lin('#7a4d2d'), {k: 2, g: .15, a: [1, 0, 0, 0]});
    // balíčky
    decks.forEach((c, i) => { const d = deck3(i, decks.length), y = hop(.6, i) * .7 + flo * (.16 + .05 * Math.sin(t * 1.1 + i * 2)), qq = qm(qe(d.r + flo * .2 * Math.sin(t * .4 + i), flo * .25 * Math.sin(t * .7 + i), flo * .2 * Math.cos(t * .6 + i * 3)), I4);
      put(G.deck, trs([d.x, .045 * (d.k || 1) + y, d.z], qq, [.36, .085, .23].map(x => x * (d.k || 1))), CAT[c], {k: 4, a: [ICN.indexOf(c), c === 'anonie' ? 1 : 0, 1.0, 0]}); if (flo < .5) blob(d.x + .012, .003 + ty, d.z + .008, .27 * (d.k || 1), .19 * (d.k || 1), .62 * (1 - flo * 2), d.r); });
    // hráči
    const s = size(pls.length);
    pls.forEach((p, i) => {
      const age = t - p.born, fall = still || age > 1.3 ? 0 : (() => { const x = age / .55; return x < 1 ? 3.2 * (1 - x * x) : .22 * Math.abs(Math.sin((x - 1) * 4.2)) * Math.exp(-(x - 1) * 3); })();
      const up = fall + hop(1, i) * 1.1 + bob(i * 1.7, .1) + (p.id === actId && !roll && !group ? .010 * Math.sin(t * 3) + .012 : 0), sh = charge > .4 ? (charge - .4) * .02 * Math.sin(t * 60 + i * 9) : 0;
      const [nx, nz] = p.n3, b = [p.p3[0] + sh, up, p.p3[2]], out = Math.atan2(nx, nz), W = (a, y, f) => [b[0] - nx * f - nz * a, y, b[2] - nz * f + nx * a]; // a = doprava od hráča, f = dopredu k stolu
      const bq = qm(qa(nz, 0, -nx, p.kick * .35 - .05), qe(out + Math.PI, 0, flo * .12 * Math.sin(t * .6 + i)));
      const mouth = p.id === actId && talking ? .25 + .7 * Math.abs(Math.sin(t * 9 + Math.sin(t * 3.1) * 2)) * (.5 + .5 * Math.sin(t * 1.7)) : p.kick > .15 || roll ? .8 : 0;
      plaything(p, i, {t, s, b, bq, W, out, mouth, ty, fall});
    });
    // kocka
    if (!noDie) {
      let {p, q: qq} = die; const cj = charge * charge;
      p = [p[0] + cj * .025 * Math.sin(t * 71), p[1] + (roll ? 0 : hop(0, 1) * .3 + flo * (.3 + .05 * Math.sin(t * 1.3)) + charge * .5), p[2] + cj * .025 * Math.cos(t * 63)];
      if (!roll) qq = qm(qe(flo * .5 * Math.sin(t * .35) + charge * charge * 9 * charge, flo * .14 * Math.sin(t * .8) + cj * .3 * Math.sin(t * 40), flo * .12 * Math.cos(t * .7)), qq);
      dieAt = p; put(G.die, trs(p, qq), WHT, {k: 3});
      const hg = Math.max(0, p[1] - DS / 2 - ty); if (flo < .5 && inT(p[0], p[2], .85)) blob(p[0] + .015, .004 + ty, p[2] + .01, .25 + hg * .25, .25 + hg * .25, .75 * Math.exp(-hg * 2.6) * (1 - flo * 2));
    }
    // rekvizity svetov
    if (propS > .03) {
      if (w1 === 0) for (const x of [-1, 1]) { // lampáše na dlažbe
        const z = propS * 1.15, X = x * 2.15, Z = -1.25, y = FLOOR; blob(X, y + .004, Z, .3, .3, .5);
        put(G.cube, trs([X, y + .02, Z], I4, [.27 * z, .04, .27 * z]), INK, {g: .4}); put(G.cube, trs([X, y + .47 * z, Z], I4, [.27 * z, .035, .27 * z]), INK, {g: .4}); put(G.cone, trs([X, y + .485 * z, Z], qe(.785), [1.5 * z, .45 * z, 1.5 * z]), INK, {g: .4});
        for (const a of [-1, 1]) for (const b of [-1, 1]) put(G.rod, trs([X + a * .115 * z, y + .03, Z + b * .115 * z], I4, [.012, .43 * z, .012]), INK, {g: .4});
        put(G.rod, trs([X, y + .04, Z], I4, [.055 * z, .2 * z, .055 * z]), CREAM, {g: .1, e: .5}); put(G.ball, trs([X, y + (.29 + .006 * Math.sin(t * 9 + x)) * z, Z], I4, [.024 * z, .055 * z, .024 * z]), [1, .62, .2], {e: 5, sh: false});
      }
      if (w1 === 1) for (let i = 0; i < 11; i++) { const sp = .28 + .05 * (i % 4), a = t * sp + i * .62, R = 1.42 + .28 * Math.sin(i * 2.3), y = .75 + .3 * Math.sin(i * 1.9) + .06 * Math.sin(t * 1.4 + i), p = [Math.sin(a) * R, y, -.35 + Math.cos(a) * R * .55], qq = qe(a + Math.PI / 2, 0, .12 * Math.sin(t * 9 + i)), z = propS * (.7 + .4 * (i % 3) / 2), c = i % 3 ? ORG : YEL; put(G.ball, trs(p, qq, [.022 * z, .045 * z, .08 * z]), c, {g: .7, sh: false}); put(G.cone, trs(off(p, qq, [0, 0, -.115 * z]), qm(qq, qm(qa(0, 1, 0, .4 * Math.sin(t * 11 + i)), qa(1, 0, 0, Math.PI / 2))), [.1 * z, .2 * z, .42 * z]), c, {sh: false}); }
      if (w1 === 6) { // mikrofóny na ramenách, plechovky a kečup
        const z = propS;
        for (const x of [-1, 1]) {
          const B0 = [x * .70 * TA, ty, .76 * TB], B1 = [x * .76 * TA, ty + .46 * z, .60 * TB], M0 = [x * .36 * TA, ty + .50 * z, .20], mq = qm(qe(x * .75), qa(1, 0, 0, 1.0)), y = z * 1.55; blob(B0[0], .0042 + ty, B0[2], .13, .13, .7);
          put(G.rod, trs(B0, I4, [.052, .035 * z, .052]), INK, {g: .3}); put(G.rod, trs(B0, I4, [.022, .11 * z, .022]), STEEL, {g: .9}); limb([B0[0], ty + .09 * z, B0[2]], B1, .021, INK, {g: .15}); limb(B1, M0, .021, INK, {g: .15}); put(G.bit, trs(B1, I4, .038), STEEL, {g: .7});
          const D0 = [M0[0], M0[1] - .10 * z, M0[2]]; limb(M0, D0, .010, STEEL, {g: .9});
          put(G.rod, trs(off(D0, mq, [0, -.085 * y, 0]), mq, [.050 * y, .115 * y, .050 * y]), INK, {g: .55}); put(G.rod, trs(off(D0, mq, [0, .030 * y, 0]), mq, [.053 * y, .010 * y, .053 * y]), GOLD, {g: .95}); put(G.ball, trs(off(D0, mq, [0, .072 * y, 0]), mq, [.052 * y, .062 * y, .052 * y]), STEEL, {k: 9});
          const c = [x * .40 * TA, ty, x > 0 ? -.34 : -.22]; put(G.can, trs(c, qe(-x * .25), 1.25 * z), WHT, {k: 11}); blob(c[0], .0042 + ty, c[2], .12, .12, .7);
        }
        for (const [x, Z, c, k] of [[.045, -.40, RED, WHT], [-.10, -.44, YEL, GRN]]) { put(G.bot, trs([x, ty, Z], I4, 1.15 * z), c, {g: .85}); put(G.cap, trs([x, ty, Z], I4, 1.15 * z), k, {g: .5}); put(G.rod, trs([x, ty + .055 * z, Z], I4, [.0625 * z, .055 * z, .0625 * z]), WHT, {g: .2, sh: false}); blob(x, .0042 + ty, Z, .12, .12, .7); }
      }
      if (w1 === 4) { for (let i = 0; i < 9; i++) { const a = i * .7 + t * .05, R = 1.6 + .25 * Math.sin(i * 3.1); put(G.cube, trs([Math.sin(a) * R, .7 + .55 * Math.sin(i * 2.2), -.4 - Math.cos(a) * R * .6], qe(t * .3 + i, t * .2 + i), propS * (.04 + .05 * ((i * .53) % 1))), lin('#6E7F78'), {g: .1, sh: false}); }
        const a = t * .16; duck([Math.sin(a) * 1.6, 1.0 + .08 * Math.sin(t), -1.5], qe(t * .3, .4 * Math.sin(t * .5), t * .21), propS * .9); }
    }
    // letiace predmety
    for (const f of fx) { const e = clamp((t - f.t) / f.d, 0, 1), dst = f.dst(), p = [0, 1, 2].map(i => mix(f.src[i], dst[i], e)); p[1] += Math.sin(e * Math.PI) * f.arc; const qq = qe(t * 9 + f.r, t * 7); if (e <= 0) continue;
      if (f.k === 0) { put(G.ball, trs(p, qq, [.075, .066, .075]), RED, {g: .9}); put(G.cone, trs(off(p, qq, [0, .05, 0]), qq, [.35, .1, .35]), GRN); }
      if (f.k === 1) { put(G.cone, trs(p, qq, .7), CAT.kto); put(G.ball, trs(p, qq, .04), YEL); }
      if (f.k === 2) duck(p, qq, .95); }
    for (const b of bits) put(b.flat ? G.cube : G.ball, trs(b.p, qe(b.a, b.a * .7), b.flat ? [b.s * 1.5, .003, b.s] : b.s * .7), b.c, {g: .4, sh: false});
    if (bolt) { const a = t - bolt.t; if (a > .38) bolt = null; else if (Math.sin(a * 60) > -.5) for (let i = 0; i < bolt.pts.length - 1; i++) { const A = bolt.pts[i], B = bolt.pts[i + 1], d = [B[0] - A[0], B[1] - A[1], B[2] - A[2]], l = Math.hypot(...d), roll1 = Math.atan2(-d[0], d[1]); put(G.cube, trs([(A[0] + B[0]) / 2, (A[1] + B[1]) / 2, (A[2] + B[2]) / 2], qa(0, 0, 1, roll1), [.028, l * 1.05, .02]), [1, .95, .75], {e: 4, sh: false}); } }
  }
  let dieAt = [0, .15, -.12]; const CREAM = lin('#EFE6D4');

  function draw() {
    const px = q * (sharp ? 1 : qm0), w = Math.max(1, Math.round(W * px)), h = Math.max(1, Math.round(H * px)); if (cv.width !== w || cv.height !== h) { cv.width = w; cv.height = h; }
    scene();
    const k = view.k, sx = shake * shake * 9 * Math.sin(now * 71), sy = shake * shake * 11 * Math.sin(now * 83 + 1), ox = view.x + CX * k + sx, oy = view.y + (CY - V0) * k + sy, f = F * k * zoom, N = .4, R = 14;
    // pohľad × priemet s posunutým stredom
    const V = new Float32Array([1, 0, 0, 0, 0, CT, ST, 0, 0, -ST, CT, 0, 0, 0, -D, 1]), cx = 2 * ox / W - 1, cy = 1 - 2 * oy / H;
    const Pm = new Float32Array([2 * f / W, 0, 0, 0, 0, 2 * f / H, 0, 0, -cx, -cy, -(R + N) / (R - N), -1, 0, 0, -2 * R * N / (R - N), 0]), VP = mul4(Pm, V);
    gl.enable(gl.DEPTH_TEST); gl.disable(gl.BLEND);
    if (shOn) {
      gl.bindFramebuffer(gl.FRAMEBUFFER, shF); gl.viewport(0, 0, 2048, 2048); gl.clear(gl.DEPTH_BUFFER_BIT); gl.useProgram(P.s.p); gl.uniformMatrix4fv(P.s.u.uLP, false, LP);
      for (const o of list) if (o.sh) { gl.uniformMatrix4fv(P.s.u.uM, false, o.M); gl.uniform3fv(P.s.u.uHa, o.ha || Z3); gl.uniform3fv(P.s.u.uHb, o.hb || Z3); gl.bindVertexArray(o.m.a); gl.drawElements(gl.TRIANGLES, o.m.n, gl.UNSIGNED_SHORT, 0); }
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    }
    const U0 = U * k * px, fr = frontR(), ip = proj(imp), tt = still ? 12 : now, lk = proj(spot);
    const bx = view.x + CX * k, by = view.y + (CY - V0) * k, common = (u, bg) => {
      gl.uniform4f(u.uV, (bg ? bx : ox) * px, h - (bg ? by : oy) * px, U0, h); gl.uniform1f(u.uT, tt); gl.uniform1i(u.uW0, w0); gl.uniform1i(u.uW1, w1); gl.uniform1f(u.uFr, fr); gl.uniform1f(u.uFlash, flash); gl.uniform3fv(u.uImp, imp);
      gl.uniform2f(u.uImpS, (ip.x - CX) / U, (CY - ip.y) / U); gl.uniform2f(u.uLook, (lk.x - CX) / U, (CY - lk.y) / U); if (u.uTb) gl.uniform2f(u.uTb, TA, TB); if (u.uWall) gl.uniform1i(u.uWall, 3);
    };
    if (w1 === 6 && !wallT) wallT = wall(); gl.activeTexture(gl.TEXTURE3); gl.bindTexture(gl.TEXTURE_2D, wallT || blank);
    // Pozadie: záhrada a štúdio stoja, takže sa počítajú raz. Živé svety sa na pomalšom stroji obnovujú redšie.
    if (bgS.split('|')[0] !== w + 'x' + h) { gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, bgT); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, w, h, 0, gl.RGBA, gl.UNSIGNED_BYTE, null); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE); gl.bindFramebuffer(gl.FRAMEBUFFER, bgF); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, bgT, 0); gl.bindFramebuffer(gl.FRAMEBUFFER, null); }
    const mov = fr < 12 || flash > .01, live = w1 !== 0 && w1 !== 6, sig = [w + 'x' + h, bx.toFixed(1), by.toFixed(1), k.toFixed(3), w0, w1, mov, TA].join('|');
    if (sig !== bgS || mov || (live && !still && now - bgAt > bgGap)) {
      bgS = sig; bgAt = now; gl.bindFramebuffer(gl.FRAMEBUFFER, bgF); gl.viewport(0, 0, w, h); gl.disable(gl.DEPTH_TEST); gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, null);
      gl.useProgram(P.bg.p); common(P.bg.u, true); gl.bindVertexArray(vao0); gl.drawArrays(gl.TRIANGLES, 0, 3); gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.enable(gl.DEPTH_TEST);
    }
    gl.viewport(0, 0, w, h); gl.clear(gl.DEPTH_BUFFER_BIT); gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, bgT);
    const M = P.m; gl.useProgram(M.p); common(M.u); gl.uniform1i(M.u.uBg, 2); gl.uniformMatrix4fv(M.u.uVP, false, VP); gl.uniformMatrix4fv(M.u.uLP, false, LP); gl.uniform3fv(M.u.uEye, EYE); gl.uniform3fv(M.u.uL, L); gl.uniform3fv(M.u.uSpot, spot); gl.uniform1f(M.u.uShOn, shOn ? 1 : 0); gl.uniform1f(M.u.uGold, gold);
    const sc = new Float32Array(24); scars.forEach((s, i) => sc.set(s, i * 4)); gl.uniform4fv(M.u.uScar, sc); gl.uniform1fv(M.u.uFc, faces.map(c => ICN.indexOf(c)));
    gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, shT); gl.uniform1i(M.u.uSh, 0); gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, icT); gl.uniform1i(M.u.uIc, 1);
    const Z4 = [0, 0, 0, 0];
    const one = o => { gl.uniformMatrix4fv(M.u.uM, false, o.M); gl.uniform3fv(M.u.uHa, o.ha || Z3); gl.uniform3fv(M.u.uHb, o.hb || Z3); gl.uniform3fv(M.u.uCol, o.c); if (o.h) gl.uniform3fv(M.u.uHr, o.h); if (o.f) gl.uniform4fv(M.u.uSt, o.f); gl.uniform1i(M.u.uKind, o.k); gl.uniform1f(M.u.uGloss, o.g); gl.uniform1f(M.u.uEmi, o.e); gl.uniform4fv(M.u.uA, o.a || Z4); gl.uniform4fv(M.u.uB, o.b || Z4); gl.bindVertexArray(o.m.a); gl.drawElements(gl.TRIANGLES, o.m.n, gl.UNSIGNED_SHORT, 0); if (o.ol || o.fz) { gl.uniform1i(M.u.uKind, o.ol ? 18 : 17); gl.uniform1f(M.u.uOl, o.ol || o.fz); gl.drawElements(gl.TRIANGLES, o.m.n, gl.UNSIGNED_SHORT, 0); } };
    for (let i = list.length - 1; i >= 0; i--) if (!list[i].bl) one(list[i]);
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); for (const o of list) if (o.bl) one(o); gl.depthMask(true); gl.disable(gl.BLEND);
    gl.depthFunc(gl.LEQUAL); gl.useProgram(P.c.p); gl.uniform1i(P.c.u.uBg, 2); gl.bindVertexArray(vao0); gl.drawArrays(gl.TRIANGLES, 0, 3); gl.depthFunc(gl.LESS);
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); gl.useProgram(P.p.p); gl.uniformMatrix4fv(P.p.u.uVP, false, VP); gl.uniform1f(P.p.u.uT, tt); gl.uniform1f(P.p.u.uPx, px * k); gl.uniform1i(P.p.u.uW0, w0); gl.uniform1i(P.p.u.uW1, w1); gl.uniform1f(P.p.u.uFr, fr); gl.uniform3fv(P.p.u.uImp, imp);
    gl.drawArrays(gl.POINTS, 0, 90); gl.depthMask(true); gl.bindVertexArray(null);
  }

  const calm = () => !roll && !fx.length && !bits.length && !bolt && charge < .01 && now - wT > 1.6 && Math.abs(view.k - goal.k) < .002 && Math.abs(view.y - goal.y) < .5 && pls.every(p => now - p.born > 1.4);
  function loop(ts) {
    raf = requestAnimationFrame(loop);
    if (!gl || gl.isContextLost()) return;
    if (queue.length) { const t0 = performance.now(); do { const k = queue.shift(); done(k, carve(k)); } while (queue.length && performance.now() - t0 < 12); dirty = true; }
    if (!shown && before) before();
    if (!shown || (still && !dirty && !roll)) return;
    // keď sa nič nedeje, stačí 30 obrázkov za sekundu (šetrí batériu)
    if (!still && sharp && calm() && ts - last < rest) return;
    const dt = Math.min(.05, Math.max(.001, (ts - last) / 1000)), raw = ts - last; last = ts; now = T(); before && before();
    step(still ? 9 : dt); draw(); dirty = false; lastT = now;
    // pomalý mobil: najprv menej bodov, nakoniec bez tieňov
    // Pomalý stroj: najprv redšie obnovuje živé pozadie, potom uberie body, ale iba kým sa niečo hýbe. Keď sa stôl upokojí, obraz je zasa ostrý.
    if (still) return;
    const c = calm(); quiet = c ? quiet + dt : 0; const was = sharp; sharp = qm0 === 1 || quiet > .12;
    if (was !== sharp) return;
    if (!c && raw < 400) { ms = ms * .9 + raw * .1; slow = raw > 26 ? slow + 1 : Math.max(0, slow - .5); if (slow > 14) { slow = 0; if (!bgGap) bgGap = .1; else if (qm0 > Math.max(.5, .8 / q)) qm0 = Math.max(.5, .8 / q, qm0 - .17); else if (shOn) shOn = false; } }
    if (c && raw < 900) { cms = cms * .9 + raw * .1; if (cms > 70) { bgGap = Math.max(bgGap, .5); rest = Math.min(200, cms * 1.6); } }
  }
  let before = null, ms = 16, cms = 30, rest = 30, quiet = 0, sharp = true, qm0 = 1, bgGap = 0;

  /* ---------- rozhranie ---------- */
  return {
    ok: false, HATS, LOOKS: TOYS.length, sculpted: () => waiting, carve,
    // tvar stola: a = polovica šírky, koľko sa zmestí
    shape(a) { a = Math.round(clamp(a, .96, 1.55) * 50) / 50; if (a === TA || !gl) return; TA = a; table(); dirty = true; }, get A() { return TA; }, on: ev,
    init(canvas) {
      if (/[?&]svg/.test(location.search)) return false;
      try {
        cv = canvas; gl = cv.getContext('webgl2', {antialias: true, alpha: false, powerPreference: 'default'}); if (!gl) return false;
        build();
      } catch (e) { console.warn('3D scéna sa nespustila:', e.message); gl = null; return false; }
      cv.addEventListener('webglcontextlost', e => e.preventDefault()); cv.addEventListener('webglcontextrestored', () => { try { build(); dirty = true; } catch {} });
      const mq = matchMedia('(prefers-reduced-motion: reduce)'), upd = () => { still = mq.matches; dirty = true; }; upd(); mq.addEventListener && mq.addEventListener('change', upd);
      const fit = () => { W = cv.clientWidth || innerWidth; H = cv.clientHeight || innerHeight; q = clamp(window.devicePixelRatio || 1, 1, 2); dirty = true; }; fit(); addEventListener('resize', fit); if (window.ResizeObserver) new ResizeObserver(fit).observe(cv);
      this.ok = true; raf = requestAnimationFrame(loop); return true;
    },
    before(fn) { before = fn; },
    // poloha stola: ľavý horný roh súradníc (0, 222) v px a mierka
    place(x, y, k, snap) { goal = {x, y, k}; if (snap || !shown || still) view = {x, y, k}; shown = true; dirty = true; },
    seats, deckSpots, dieSpot, proj,
    players(l, o = {}) {
      const n = l.length, s = size(n), an = angles(n), old = new Map(pls.map(p => [p.id, p])), T1 = T();
      pls = l.map((p, i) => { const r = an[i], h = seat3(r, s), e = old.get(p.id), lk = Number.isInteger(p.look) ? p.look : hash(p.id) % TOYS.length; return Object.assign(e || {id: p.id, born: o.drop && !still ? T1 + i * .06 : -9, tom: 0, sot: 0, kick: 0, ducks: 0, dizzy: 0, ya: 0, pi: 0, ph: hash(p.id) % 628 / 100}, {n: p.n, look: clamp(lk, 0, TOYS.length - 1), n3: [r.nx, r.nz], off: r.o, c: lin(p.col), hat: clamp(p.hat | 0, 0, HATS.length - 1), p3: [h[0], 0, h[2]], h3: h}); });
      LOD = l.length > 9 || Math.min(innerWidth, innerHeight) < 600 ? 1.7 : 1.25; actId = o.active || null; talking = !!o.talking; group = !!o.group; dirty = true;
    },
    decks(l) { decks = l || []; dirty = true; }, faces(c) { faces = c.slice(0, 6); dirty = true; }, die(on) { noDie = !on; dirty = true; },
    charge(v) { charge = still ? 0 : v; }, gold(v) { goldTo = v ? 1 : 0; dirty = true; },
    world(name, quiet) { const w = WID[name] || 0; dirty = true; if (w === w1) return; w0 = w1; w1 = w; imp = noDie ? [0, 0, .4] : [die.p[0], .1, die.p[2]]; wT = quiet || still ? -9 : T(); if (quiet) w0 = w; },
    get now() { return Object.keys(WID)[w1]; },
    // hod: f = stena, ktorá padne; vráti trvanie v ms
    roll(f, {seed = 1, power = .3, angle = 0} = {}) {
      const s = simulate(seed, power, angle); hits = []; now = T();
      roll = {t: now, up: charge > .3 ? .34 : .46, from: [dieAt[0], Math.max(DS / 2, dieAt[1]), dieAt[2]], qf: die.q, s, C: remap(f, s.top, s.q), hi: 0, power, seed}; charge = 0;
      return (roll.up + s.out.length / 120) * 1000 + 40;
    },
    show(f) { roll = null; const q1 = qe(.42); die = {p: [0, DS / 2, -.12], q: qm(q1, remap(f, 4, q1))}; dieAt = die.p; dirty = true; },
    // hoď vec: 0 paradajka, 1 konfety, 2 kačica, 3 blesk. to = null znamená do tvojej obrazovky, from = null od teba
    toss(k, from, to) {
      if (still) { land({k, to}); dirty = true; return; }
      const a = pls.find(p => p.id === from), b = pls.find(p => p.id === to), T1 = T(); if (to && !b) return;
      if (k === 3) { flash = .55; if (b) { const h = b.h3, pts = []; for (let i = 0; i <= 7; i++) pts.push([h[0] + (i ? (Math.random() - .5) * .3 : 0), h[1] + .15 + i * .36, h[2]]); bolt = {t: T1, pts}; b.sot = 1; b.kick = 1; b.dizzy = T1 + 1.4; shake = Math.max(shake, .5); } ev.land && ev.land(3); if (!to) ev.mine && ev.mine(3); return; }
      const src = a ? [...a.h3] : [0, D * ST * .72 - .5, D * CT * .8], d = .62 + Math.random() * .16;
      fx.push({k, to: to || null, src, dst: () => b ? [b.h3[0], b.h3[1] + (k === 2 ? .15 : 0), b.h3[2]] : [0, D * ST * .86, D * CT * .86], t: T1, d, arc: a && b ? .7 : .35, r: Math.random() * 6}); fx = fx.slice(-24);
    },
    clean(id) { const p = pls.find(x => x.id === id); if (p) p.tom = Math.min(p.tom, .4); }, reset() { scars = []; for (const p of pls) { p.ducks = 0; p.tom = p.sot = 0; } },
    hide() { shown = false; },
    // fotka stola: výrez plátna od y -50 po 300 v súradniciach stola
    photo() { const sh = shake; shake = 0; sharp = true; now = T(); draw(); shake = sh; const k = view.k * q, c = document.createElement('canvas'); c.width = 1080; c.height = 970; c.getContext('2d').drawImage(cv, view.x * q, (view.y - 58 * view.k) * q, 390 * k, 350 * k, 0, 0, 1080, 970); return c; },
    debug: () => ({q, qm0, sharp, cms, rest, bgGap, ms, shOn, w0, w1, die, roll: !!roll, pls, scars, simulate, remap, AX, qr, qm, slow, gl, now, view, step(n) { for (let i = 0; i < n; i++) { now = T(); step(1 / 30); } draw(); }}),
  };
})();
// vo vlákne na pozadí: príde názov sochy, odíde hotová sieť
if (typeof document === 'undefined' && typeof postMessage === 'function') onmessage = e => { const m = Scena.carve(e.data); postMessage({key: e.data, v: m.v, ix: m.ix}, [m.v.buffer, m.ix.buffer]); };
