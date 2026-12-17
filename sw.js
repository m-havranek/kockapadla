/* Kocka padla ako appka: hra cez kód potrebuje internet (hráči sa spájajú cez Supabase),
   hra na jednom mobile ide aj bez neho, lebo súbory hry sú v cache.
   Vlastné súbory: najprv zo siete (vždy najnovšia verzia), bez siete z cache.
   Písma a knižnice z CDN: z cache, kým sú v nej. Pri zmene súborov zvýš V. */
const V = 'kocka-padla-9';
const SHELL = ['./', 'index.html', 'otazky.js', 'manifest.webmanifest', 'icon.svg', 'icon-180.png', 'icon-192.png', 'icon-512.png', 'fonts/familjen-grotesk-latin.woff2', 'fonts/familjen-grotesk-latin-ext.woff2', 'fonts/hanken-grotesk-j.woff2'];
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
  } else if (/^cdn\.jsdelivr\.net$/.test(u.hostname)) {
    e.respondWith(caches.open(V).then(c => c.match(r).then(m => m || fetch(r).then(n => { if (n.ok || n.type === 'opaque') c.put(r, n.clone()); return n; }))));
  }
});
