/* Provably fair verifier. Runs entirely in your browser (or in Node 18+): nothing here talks to the casino.
   Random numbers: number #i = bytes [4*(i%8) .. +4) of HMAC_SHA256(key = server seed, msg = "client:nonce:block"), block = floor(i/8), read big-endian.
   rf() = number / 2^32.  rnd(n) = number % n, skipping numbers >= floor(2^32/n)*n. */
(function (root) {
  const enc = new TextEncoder(), hex = b => [...new Uint8Array(b)].map(x => x.toString(16).padStart(2, '0')).join('');
  const subtle = () => { const s = root.crypto && root.crypto.subtle; if (!s) throw new Error('This browser needs a secure page (https or localhost) to run the check.'); return s; };
  const sha256 = async t => hex(await subtle().digest('SHA-256', enc.encode(t)));
  async function words(seed, client, nonce, count) {
    const key = await subtle().importKey('raw', enc.encode(seed), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']), out = [];
    for (let b = 0; out.length < count; b++) {
      const d = new DataView(await subtle().sign('HMAC', key, enc.encode(`${client}:${nonce}:${b}`)));
      for (let j = 0; j < 8; j++) out.push(d.getUint32(j * 4, false));
    }
    return out.slice(0, count);
  }
  const RED = [1, 3, 5, 7, 9, 12, 14, 16, 18, 19, 21, 23, 25, 27, 30, 32, 34, 36];
  const RB = {
    Red: [n => RED.includes(n), 2], Black: [n => n && !RED.includes(n), 2], Odd: [n => n && n % 2 === 1, 2], Even: [n => n && n % 2 === 0, 2],
    '1–18': [n => n >= 1 && n <= 18, 2], '19–36': [n => n >= 19, 2], '1st 12': [n => n >= 1 && n <= 12, 3], '2nd 12': [n => n >= 13 && n <= 24, 3], '3rd 12': [n => n >= 25, 3],
  };
  // Replays one round from its random numbers W. Returns what the numbers produce and whether it matches what the casino recorded.
  function replay(rec, W) {
    const P = rec.params || {}, R = rec.req || {}, res = rec.result || {}, bet = rec.bet, rows = [], checks = [];
    if (P.max === undefined) return { supported: false, used: 0, checks: [], rows: [['Note', 'This record has no odds attached, so only the seed fingerprint and the raw random numbers below can be checked. Outcome replay is not available.']] };
    let i = 0;
    const u = () => { if (i >= W.length) throw new Error('The record holds fewer random numbers than this game needs.'); return W[i++]; };
    const f = () => u() / 4294967296;
    const rnd = n => { const lim = Math.floor(4294967296 / n) * n; let x; do { x = u(); } while (x >= lim); return x % n; };
    const pay = x => { x = Math.min(x, P.max); const fl = Math.floor(x); return fl + (f() < x - fl ? 1 : 0); }; // payouts are rounded randomly so rounding never favours the house
    const chk = (n, a, b) => checks.push([n, a, b, String(a) === String(b)]);
    const g = rec.game + '.' + rec.action;
    if (g === 'coin.play') {
      const roll = f(), win = roll < P.w, r = win ? R.side : (R.side === 'Heads' ? 'Tails' : 'Heads');
      rows.push(['You picked', R.side], ['Roll', roll.toFixed(8)], ['Win if roll is below', P.w.toFixed(6) + ' (' + (P.w * 100).toFixed(2) + '%)'], ['Coin landed', r]);
      const p = pay(win ? bet * P.p : 0); chk('Coin landed', res.res, r); chk('Payout', rec.pay, p);
    } else if (g === 'dice.play') {
      const n = Math.min(20, Math.max(1, R.n | 0)), hi = R.mode !== 'Lowest', Rl = () => Array.from({ length: n }, () => rnd(100) + 1), sum = a => a.reduce((x, v) => x + v, 0);
      let ya = Rl(), ca = Rl(), y = sum(ya), c = sum(ca), w = y !== c && (hi ? y > c : y < c), swapped = false;
      if (w) { const d = f(); swapped = d < Math.max(0, 1 - 2 * P.w); rows.push(['Edge draw', d.toFixed(8) + (swapped ? ' (below ' + Math.max(0, 1 - 2 * P.w).toFixed(6) + ': this win became a loss)' : ' (not below ' + Math.max(0, 1 - 2 * P.w).toFixed(6) + ': win stands)')]); if (swapped) { [ya, ca] = [ca, ya]; [y, c] = [c, y]; w = false; } }
      rows.unshift(['Mode', (hi ? 'Highest' : 'Lowest') + ', ' + n + ' dice'], ['Your dice', ya.join(', ') + '  = ' + y], ['House dice', ca.join(', ') + '  = ' + c]);
      const p = pay(y === c ? bet : w ? bet * P.p : 0); chk('Your total', res.y, y); chk('House total', res.c, c); chk('Payout', rec.pay, p);
    } else if (g === 'roulette.play') {
      let t, m; if (RB[R.pick]) [t, m] = RB[R.pick]; else { const x = R.num; t = n => n === x; m = 36; }
      let n = rnd(37); const first = n, q = P.q;
      rows.push(['You bet on', R.pick || ('Number ' + R.num)], ['Spin', String(first)]);
      if (t(n) && q > 0) { const d = f(); const flip = d < q; rows.push(['Edge draw', d.toFixed(8) + (flip ? ' (below ' + q.toFixed(6) + ': this win became a loss)' : ' (not below ' + q.toFixed(6) + ': win stands)')]); if (flip) { const L = [...Array(37).keys()].filter(x => !t(x)); n = L[rnd(L.length)]; rows.push(['Replaced by', String(n)]); } }
      const p = pay(t(n) ? bet * m * P.rfac : 0); chk('Number', res.n, n); chk('Payout', rec.pay, p);
    } else if (g === 'crash.play') {
      const t = Math.round(Math.min(1000, Math.max(1.01, +R.target || 2)) * 100) / 100, r = f(), cp = Math.max(1, Math.floor(100 * (1 - P.edge) / (1 - r)) / 100);
      rows.push(['Your target', t.toFixed(2) + '×'], ['Roll', r.toFixed(8)], ['Crash point', 'floor(100 × (1 − edge) ÷ (1 − roll)) ÷ 100 = ' + cp.toFixed(2) + '×'], ['House edge used', (P.edge * 100).toFixed(2) + '%']);
      const p = pay(cp >= t ? bet * t : 0); chk('Crash point', res.cp, cp); chk('Payout', rec.pay, p);
    } else if (g === 'crashm.start') {
      const r = f(), cp = Math.min(1000, Math.max(1, Math.floor(100 * (1 - P.edge) / (1 - r)) / 100));
      rows.push(['Roll', r.toFixed(8)], ['Crash point of this round', cp.toFixed(2) + '×'], ['House edge used', (P.edge * 100).toFixed(2) + '%']);
      if (cp <= 1) chk('Instant bust', res.crashed === true, true);
      else rows.push(['Note', 'The round crashes at this multiplier. If you cashed out earlier, that cash-out has its own record.']);
    } else if ((g === 'crashm.cash' || g === 'crashm.tick') && res.m !== undefined) {
      rows.push(['Cash-out multiplier', res.m.toFixed(2) + '×']); const p = pay(res.k * res.m); chk('Payout', rec.pay, p);
    } else {
      rows.push(['Game', rec.game + ' / ' + rec.action], ['Note', 'The raw random numbers are checked below. A step-by-step replay for this game is not built into the verifier yet.']);
      return { supported: false, rows, checks, used: i };
    }
    chk('Random numbers used', rec.draws, i);
    return { supported: true, rows, checks, used: i };
  }
  async function verifyRecord(rec) {
    if (!rec.seed) return { pending: true, hash: rec.hash };
    const hashOk = (await sha256(rec.seed)) === rec.hash, W = await words(rec.seed, rec.client, rec.nonce, rec.draws);
    let rp; try { rp = replay(rec, W); } catch (e) { rp = { supported: false, rows: [['Error', e.message]], checks: [], used: 0 }; }
    return { hashOk, W, ...rp, rec };
  }
  const esc = x => String(x).replace(/[&<>"']/g, c => '&#' + c.charCodeAt(0) + ';');
  const banner = (ok, big, small) => '<div style="margin:0 0 14px;padding:14px 16px;border-radius:10px;border:1px solid ' + (ok ? '#2ad17a' : '#ff4d5a') + ';background:' + (ok ? '#2ad17a1f' : '#ff4d5a1f') + '"><div style="font-size:18px;font-weight:800;color:' + (ok ? '#2ad17a' : '#ff4d5a') + '">' + (ok ? '✓ ' : '✗ ') + big + '</div><div style="margin-top:4px;color:#cfd8ff;font-size:14px">' + small + '</div></div>';
  function html(v) {
    if (v.pending) return '<div class="tot">This bet used a server seed that is still hidden (only its fingerprint <code>' + esc(v.hash) + '</code> is public). Change your seeds first and it will be revealed.</div>';
    const ok = x => '<b class="' + (x ? 'up' : 'dn') + '">' + (x ? '✓ matches' : '✗ does not match') + '</b>';
    const bad = v.checks.some(c => !c[3]);
    let h = (v.hashOk && !bad ? banner(true, 'Verified: random numbers fixed before the bet', 'The revealed server seed matches the fingerprint saved with this bet, and the random numbers below come from it. Compare that fingerprint with the one you saved before betting.') : banner(false, 'Verification failed', v.hashOk ? 'The numbers do not match the recorded result.' : 'The server seed does not match the fingerprint saved with this bet.')) + '<table class="ht"><tr><td>Server seed fingerprint</td><td>' + ok(v.hashOk) + ' <span class="tot">SHA-256(server seed) equals the fingerprint saved before the bet</span></td></tr>';
    v.rows.forEach(r => { h += '<tr><td>' + esc(r[0]) + '</td><td style="white-space:normal">' + esc(r[1]) + '</td></tr>'; });
    v.checks.forEach(c => { h += '<tr><td>' + esc(c[0]) + '</td><td>recorded <b>' + esc(c[1]) + '</b> · replayed <b>' + esc(c[2]) + '</b> ' + ok(c[3]) + '</td></tr>'; });
    h += '</table><div class="lab"><span>Random numbers (' + v.W.length + ')</span></div><div class="tot" style="word-break:break-all;font-family:ui-monospace,monospace;font-size:12px">' + v.W.slice(0, 40).map((x, i) => '#' + i + ' ' + (x / 4294967296).toFixed(8)).join(' · ') + (v.W.length > 40 ? ' …' : '') + '</div>';
    return h;
  }
  root.Fair = { sha256, words, replay, verifyRecord, html, banner };
  if (typeof module !== 'undefined') module.exports = root.Fair;
})(typeof window !== 'undefined' ? window : globalThis);
