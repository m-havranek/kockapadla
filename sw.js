/* Kocka padla ako appka: hra cez kód potrebuje internet (hráči sa spájajú cez Supabase),
   hra na jednom mobile ide aj bez neho, lebo súbory hry sú v cache.
   Vlastné súbory: najprv zo siete (vždy najnovšia verzia), bez siete z cache.
   Písma a knižnice sú tiež vlastné súbory (fonts, vendor). Pri zmene súborov zvýš V. */
const V = 'kocka-padla-22';
const SHELL = ['./', 'index.html', 'otazky.js', 'scena.js', 'zvuk.js', 'prd-cover.webp', 'prd-1.webp', 'prd-2.webp', 'prd-3.webp', 'manifest.webmanifest', 'icon.svg', 'icon-180.png', 'icon-192.png', 'icon-512.png', 'fonts/familjen-grotesk-latin.woff2', 'fonts/familjen-grotesk-latin-ext.woff2', 'fonts/hanken-grotesk-j.woff2', 'vendor/supabase-2.120.1.js', 'vendor/qrcode-generator-1.4.4.js'];
self.addEventListener('install', e => e.waitUntil(caches.open(V).then(c => c.addAll(SHELL.map(u => new Request(u, {cache: 'reload'})))).then(() => self.skipWaiting())));
self.addEventListener('activate', e => e.waitUntil(caches.keys().then(k => Promise.all(k.filter(x => x !== V).map(x => caches.delete(x)))).then(() => self.clients.claim())));
self.addEventListener('fetch', e => {
  const r = e.request, u = new URL(r.url);
  if (r.method !== 'GET' || !/^https?:$/.test(u.protocol)) return;
  if (u.origin === location.origin) {
    e.respondWith(fetch(r, {cache: 'no-cache'}).then(n => {
      if (n.ok) { const c = n.clone(); caches.open(V).then(x => x.put(r, c)); }
      return n;
    }).catch(() => caches.match(r, {ignoreSearch: true}).then(m => m || caches.match('index.html'))));
  }
});
