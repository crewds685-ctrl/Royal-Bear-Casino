// Casino server: Discord bot + Discord login + wallet + provably server-side games.
const { spawn } = require('child_process');
let currentWebsiteLink = null;
let tunnelProcess = null;
const crypto = require('crypto'), express = require('express'), cookies = require('cookie-session'), Database = require('better-sqlite3');
const { Client, GatewayIntentBits, REST, Routes, SlashCommandBuilder, PermissionFlagsBits, EmbedBuilder, AttachmentBuilder, ActionRowBuilder, ButtonBuilder, ButtonStyle, ModalBuilder, TextInputBuilder, TextInputStyle, ChannelType } = require('discord.js');
const path = require('path');
const E = process.env, GUILD = E.GUILD_ID, MIN = 50, MAX = 3000, START = +E.START_COINS || 0;
const EDGE = Math.min(0.5, Math.max(0, E.HOUSE_EDGE === undefined ? 0.05 : +E.HOUSE_EDGE)); // 0.05 = 5% house edge on every game (shown to players in the site footer)
const RAKEBACK = Math.max(0, E.RAKEBACK === undefined ? 0.0125 : +E.RAKEBACK); // 0.0125 = 1.25% of every wager comes back as claimable rakeback
const SPECIAL = Math.min(0.5, E.SPECIAL_EDGE === undefined ? 0.08 : +E.SPECIAL_EDGE); // Bloom Collector + the Beesmas games (8% by default)
const HILO_EXTRA = E.HILO_EXTRA === undefined ? 0.02 : +E.HILO_EXTRA; // Hi-Lo: a little above the main edge
const COINCRASH_EXTRA = E.COINCRASH_EXTRA === undefined ? 0.075 : +E.COINCRASH_EXTRA; // Coinflip + both Crash games: 7.5 points above the main edge
const CRASH_SPEED = Math.max(0.05, +E.CRASH_SPEED || 0.22); // Manual Crash: multiplier growth per second (e^(speed x seconds)). The old value was 0.15

/* ---------- wallet ---------- */
const db = new Database('casino.db');
db.exec(`create table if not exists users(id text primary key,name text,bal integer not null default 0);
create table if not exists ledger(ts integer,uid text,delta integer,why text,by text)`);
if (!db.prepare('pragma table_info(users)').all().some(c => c.name === 'wagered')) {
  db.exec('alter table users add column wagered integer not null default 0');
  db.exec(`update users set wagered = coalesce((select -sum(delta) from ledger where ledger.uid=users.id and ledger.why='bet'),0) - coalesce((select sum(delta) from ledger where ledger.uid=users.id and ledger.why='pvp_refund'),0)`);
}
if (!db.prepare('pragma table_info(users)').all().some(c => c.name === 'rake')) {
  db.exec('alter table users add column rake real not null default 0');
  db.prepare('update users set rake = wagered * ?').run(RAKEBACK); // credit rakeback for past wagers too
}
const FREE_START = +E.FREE_COINS || 10000; // coins each player gets in free play
if (!db.prepare('pragma table_info(users)').all().some(c => c.name === 'fbal')) db.exec(`alter table users add column fbal integer not null default ${FREE_START}`);

/* ---------- house edge per game ----------
   Every game has its own edge. Order of priority:
   1) set in Discord with /setedge (saved in casino.db, survives restarts)
   2) EDGE_<GAME> in .env, e.g. EDGE_COIN=0.125 (12.5%)
   3) the built-in default: HOUSE_EDGE, plus the extras for Coinflip/Crash/Hi-Lo and the special games */
db.exec('create table if not exists settings(k text primary key, v text)');
const GAME_NAMES = { coin: 'Coinflip', pvp: 'Coinflip PvP', dice: 'Dice', roulette: 'Roulette', slots: 'Slots', crash: 'Crash', crashm: 'Manual Crash', keno: 'Keno', jelly: 'Royal Jelly', baccarat: 'Baccarat', hilo: 'Hi-Lo', mines: 'Gem Miner', bj: 'Blackjack', xmas: "Santa's Wheel", bloom: 'Bloom Collector', gift: 'Beesmas Gift Drop', tree: 'Beesmas Tree Climb' };
const clampE = x => Math.min(0.5, Math.max(0, x));
const GE_DEFAULT = { jelly: 0.04, slots: 0.015, xmas: EDGE + 0.075, coin: EDGE + COINCRASH_EXTRA, crash: EDGE + COINCRASH_EXTRA, crashm: EDGE + COINCRASH_EXTRA, hilo: EDGE + HILO_EXTRA, bloom: SPECIAL, gift: SPECIAL, tree: SPECIAL };
const GE = {};
let KNAT = true; // true until Keno's edge is set with /setedge or EDGE_KENO
function loadEdges() {
  KNAT = !(E.EDGE_KENO !== undefined && E.EDGE_KENO !== '' && Number.isFinite(+E.EDGE_KENO));
  for (const g of Object.keys(GAME_NAMES)) {
    const env = E['EDGE_' + g.toUpperCase()];
    GE[g] = clampE(env !== undefined && env !== '' && Number.isFinite(+env) ? +env : (GE_DEFAULT[g] ?? EDGE));
  }
  for (const r of db.prepare("select k,v from settings where k like 'edge:%'").all()) { const g = r.k.slice(5); if (g in GAME_NAMES && Number.isFinite(+r.v)) { GE[g] = clampE(+r.v); if (g === 'keno') KNAT = false; } }
}
loadEdges();
const OV = {}; // per-game odds set with /setodds: { p: payout multiplier, w: win chance }. Only Coinflip and Dice.
const ODDS_GAMES = ['coin', 'dice'];
function loadOdds() {
  for (const g of ODDS_GAMES) delete OV[g];
  for (const r of db.prepare("select k,v from settings where k like 'odds:%'").all()) {
    const g = r.k.slice(5); if (!ODDS_GAMES.includes(g)) continue;
    try { const o = JSON.parse(r.v); OV[g] = { p: Number.isFinite(+o.p) ? +o.p : null, w: Number.isFinite(+o.w) ? +o.w : null }; } catch {}
  }
  for (const g of Object.keys(OV)) GE[g] = clampE(1 - oddsOf(g).p * oddsOf(g).w);
}
// payout multiplier and win chance for a game: your /setodds values if set, otherwise 2x and (1 - edge) / 2
const oddsOf = g => ({ p: OV[g]?.p ?? 2, w: OV[g]?.w ?? (1 - ed(g)) / 2 });
const ed = g => GE[g] ?? EDGE;
const setEdge = (g, x) => { // an edge set directly replaces any /setodds values for that game
  GE[g] = clampE(x); if (g === 'keno') KNAT = false; db.prepare('insert into settings(k,v) values(?,?) on conflict(k) do update set v=excluded.v').run('edge:' + g, String(GE[g]));
  if (ODDS_GAMES.includes(g)) { db.prepare('delete from settings where k=?').run('odds:' + g); delete OV[g]; }
};
const setOdds = (g, p, w) => {
  const cur = oddsOf(g), o = { p: p ?? cur.p, w: w ?? cur.w };
  db.prepare('insert into settings(k,v) values(?,?) on conflict(k) do update set v=excluded.v').run('odds:' + g, JSON.stringify(o));
  OV[g] = o; GE[g] = clampE(1 - o.p * o.w); return o;
};
loadOdds();
db.prepare("delete from settings where k like 'keep:%'").run(); // old /setwinrate values are no longer used
const pct = x => +(x * 100).toFixed(2) + '%';
const q = {
  get: db.prepare('select * from users where id=?'),
  ins: db.prepare('insert or ignore into users(id,name,bal) values(?,?,?)'),
  upd: db.prepare('update users set bal=bal+? where id=?'),
  log: db.prepare('insert into ledger values(?,?,?,?,?)'),
  wag: db.prepare('update users set wagered=wagered+? where id=?'),
  rk: db.prepare('update users set rake=rake+? where id=?'),
  fupd: db.prepare('update users set fbal=fbal+? where id=?'),
  fset: db.prepare('update users set fbal=? where id=?'),
};
const user = (id, name) => { q.ins.run(id, name, START); return q.get.get(id); };
const isF = id => id[0] === 'F', real = id => (isF(id) ? id.slice(1) : id); // 'F' + id = that player's separate free-play account
const bal = id => (isF(id) ? q.get.get(real(id)).fbal : q.get.get(id).bal);
const adj = (id, d, why, by) => {
  if (isF(id)) { q.fupd.run(d, real(id)); return; } // free play: no ledger, no wagered, no rakeback
  q.upd.run(d, id); q.log.run(Date.now(), id, d, why, by || null);
};
/* ---------- provably fair ----------
   Every real-coin request draws its random numbers from a stream made of
     HMAC_SHA256(key = server seed, message = clientSeed:nonce:block)  (block = 0,1,2...)
   Each block is 32 bytes = eight 32-bit numbers. Number #i is block floor(i/8), word i%8, read big-endian.
   rf() = number / 2^32.  rnd(n) = number % n, skipping numbers >= floor(2^32/n)*n so there is no modulo bias.
   The player only sees SHA-256(server seed) until they change seeds, then the seed is revealed and any bet can be replayed.
   Free play, Discord commands and the daily wheel use plain crypto randomness and are not part of this. */
db.exec(`create table if not exists fair_seeds(id integer primary key autoincrement, uid text not null, server_seed text not null, server_hash text not null, next_seed text not null, next_hash text not null, client_seed text not null, nonce integer not null default 0, revealed integer not null default 0, ts integer);
create index if not exists fair_seeds_uid on fair_seeds(uid, revealed);
create table if not exists fair_rounds(id integer primary key autoincrement, uid text not null, seed_id integer not null, nonce integer not null, game text, action text, bet integer, pay integer, draws integer, req text, params text, result text, ts integer);
create index if not exists fair_rounds_uid on fair_rounds(uid, id)`);
const sha = x => crypto.createHash('sha256').update(x).digest('hex');
let FAIR = null; // set only while one real-coin game request runs (the handler never awaits, so nothing else can draw in between)
const fairU32 = () => { const f = FAIR, i = f.i++, b = i >> 3; if (!f.blk[b]) f.blk[b] = crypto.createHmac('sha256', f.seed).update(`${f.client}:${f.nonce}:${b}`).digest(); return f.blk[b].readUInt32BE((i & 7) * 4); };
const rnd = n => { if (!(n >= 1)) throw new RangeError('rnd(n) needs n >= 1'); if (!FAIR) return crypto.randomInt(n); const lim = Math.floor(2 ** 32 / n) * n; let u; do { u = fairU32(); } while (u >= lim); return u % n; };
const rf = () => FAIR ? fairU32() / 2 ** 32 : crypto.randomInt(2 ** 32) / 2 ** 32;
const fp = o => { if (FAIR) Object.assign(FAIR.params, o); }; // published parameters a game used (win chance, edge...), saved with the round so it can be replayed
const fairNewRow = (uid, client, seed) => {
  seed = seed || crypto.randomBytes(32).toString('hex'); const nx = crypto.randomBytes(32).toString('hex');
  const r = db.prepare('insert into fair_seeds(uid,server_seed,server_hash,next_seed,next_hash,client_seed,nonce,revealed,ts) values(?,?,?,?,?,?,0,0,?)').run(uid, seed, sha(seed), nx, sha(nx), client, Date.now());
  return db.prepare('select * from fair_seeds where id=?').get(r.lastInsertRowid);
};
const fairActive = uid => db.prepare('select * from fair_seeds where uid=? and revealed=0 order by id desc limit 1').get(uid) || fairNewRow(uid, crypto.randomBytes(8).toString('hex'));
const fairBegin = uid => { const r = fairActive(uid); return FAIR = { id: r.id, seed: r.server_seed, client: r.client_seed, nonce: r.nonce, i: 0, blk: [], params: { max: MAX_PAYOUT } }; };
const fairSave = (f, uid, game, action, b, o) => {
  if (!f.i) return null;
  const { free, ...rq } = b || {};
  return +db.prepare('insert into fair_rounds(uid,seed_id,nonce,game,action,bet,pay,draws,req,params,result,ts) values(?,?,?,?,?,?,?,?,?,?,?,?)')
    .run(uid, f.id, f.nonce, game, action, typeof o.k === 'number' ? o.k : null, typeof o.pay === 'number' ? o.pay : null, f.i, JSON.stringify(rq).slice(0, 1000), JSON.stringify(f.params), JSON.stringify(o).slice(0, 20000), Date.now()).lastInsertRowid;
};
const fairEnd = f => { if (f.i) db.prepare('update fair_seeds set nonce=? where id=?').run(f.nonce + 1, f.id); FAIR = null; };
function bet(u, b, follow) { // follow = double down / split / joining a duel
  b = Math.floor(+b);
  if (!(b >= MIN && b <= MAX)) throw `Bet must be between ${MIN} and ${MAX}.`;
  if (b > bal(u)) throw 'Not enough coins. Ask a server admin for more.';
  adj(u, -b, 'bet'); if (!isF(u)) { q.wag.run(b, u); q.rk.run(b * RAKEBACK, u); } return b;
}
// Payouts are rounded randomly (e.g. 97.4 pays 97 or 98 with the right odds) so rounding never adds to the house edge.
const MAX_PAYOUT = Math.max(MAX, +E.MAX_PAYOUT || 10000); // most a single round can ever pay out (bet included). Stops one lucky streak from winning a fortune.
const pay = (u, x) => { x = Math.min(x, MAX_PAYOUT); const f = Math.floor(x); x = f + (rf() < x - f ? 1 : 0); if (x > 0) adj(u, x, 'win'); return x; };

/* ---------- games (all outcomes decided here, never in the browser) ---------- */
const S = new Map(); // live rounds
const G = {};
const RED = [1, 3, 5, 7, 9, 12, 14, 16, 18, 19, 21, 23, 25, 27, 30, 32, 34, 36];
const RK = ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'], ST = '♠♥♦♣';

// Coinflip: the house edge lowers your WIN CHANCE, the payout is always a full 2x.
// Win chance = (1 - edge) / 2, so a 12.5% edge means you win 43.75% of flips.
const coinWinChance = () => oddsOf('coin').w;
G['coin.play'] = (u, b) => {
  if (!['Heads', 'Tails'].includes(b.side)) throw 'Pick heads or tails.';
  const k = bet(u, b.bet), win = (fp({ w: oddsOf('coin').w, p: oddsOf('coin').p }), rf() < coinWinChance()), res = win ? b.side : (b.side === 'Heads' ? 'Tails' : 'Heads');
  return { k, res, pay: pay(u, win ? k * oddsOf('coin').p : 0) };
};
// Dice: roll 1-100 per die vs the computer; ties refund
G['dice.play'] = (u, b) => {
  const n = Math.min(20, Math.max(1, b.n | 0)), hi = b.mode !== 'Lowest', k = bet(u, b.bet);
  const R = () => Array.from({ length: n }, () => rnd(100) + 1), sum = a => a.reduce((x, v) => x + v, 0);
  let ya = R(), ca = R(), y = sum(ya), c = sum(ca), w = y !== c && (hi ? y > c : y < c);
  const dO = oddsOf('dice'); fp({ w: dO.w, p: dO.p });
  if (w && rf() < Math.max(0, 1 - 2 * dO.w)) { [ya, ca] = [ca, ya]; [y, c] = [c, y]; w = false; } // house edge: this win becomes a loss (rolls are symmetric, so the swap is a normal-looking loss)
  return { k, y, c, ya, ca, pay: pay(u, y === c ? k : w ? k * dO.p : 0) };
};
// Roulette: European single zero. Edge is the zero (2.7%), as in a real casino.
const RB = {
  Red: [n => RED.includes(n), 2], Black: [n => n && !RED.includes(n), 2], Odd: [n => n && n % 2 === 1, 2], Even: [n => n && n % 2 === 0, 2],
  '1–18': [n => n >= 1 && n <= 18, 2], '19–36': [n => n >= 19, 2], '1st 12': [n => n >= 1 && n <= 12, 3], '2nd 12': [n => n >= 13 && n <= 24, 3], '3rd 12': [n => n >= 25, 3],
};
G['roulette.play'] = (u, b) => {
  let t, m;
  if (RB[b.pick]) [t, m] = RB[b.pick];
  else { const x = b.num; if (!Number.isInteger(x) || x < 0 || x > 36) throw 'Choose a number or outside bet.'; t = n => n === x; m = 36; }
  const k = bet(u, b.bet); let n = rnd(37);
  const q = rouletteLoseChance(); fp({ q, rfac: q > 0 ? 1 : RF() }); // chance a winning spin is turned into a losing number
  if (t(n) && q > 0 && rf() < q) { const L = Array.from({ length: 37 }, (_, i) => i).filter(i => !t(i)); n = L[rnd(L.length)]; }
  return { k, n, pay: pay(u, t(n) ? k * m * (q > 0 ? 1 : RF()) : 0) };
};
// Roulette payout factor: scales every roulette payout so the return to player is exactly 1 - edge
const RF = () => (1 - ed('roulette')) * 37 / 36;
// Fair roulette pays back 36/37. To reach 1 - edge we turn a share of winning spins into losses instead of cutting payouts.
const rouletteLoseChance = () => Math.max(0, 1 - 37 * (1 - ed('roulette')) / 36);
// Slots: 3 reels, 5 symbols. The first symbols are common, the last ones are rare.
// Three of a kind pays SLOT_T for that symbol. Exactly two matching pays SLOT_P for the matching symbol. Anything else loses.
// Symbol chances (per reel): 33% / 33% / 21% / 8% / 5%. With these numbers about 98.5% comes back (1.5% edge), and every
// payout is scaled so the return is exactly 1 - edge (see /setedge).
const SLOT_W = [330, 330, 210, 80, 50], SLOT_T = [3, 6, 15, 40, 100], SLOT_P = [0.5, 1, 1, 2, 3];
const SLOT_BASE = (() => { const t = SLOT_W.reduce((a, x) => a + x, 0), w = SLOT_W.map(x => x / t); return w.reduce((a, p, i) => a + p ** 3 * SLOT_T[i] + 3 * p * p * (1 - p) * SLOT_P[i], 0); })();
const SF = () => (1 - ed('slots')) / SLOT_BASE;
const slotSym = () => { let r = rnd(1000); for (let i = 0; i < 5; i++) { if (r < SLOT_W[i]) return i; r -= SLOT_W[i]; } return 4; };
G['slots.info'] = () => ({ t: SLOT_T.map(x => +(x * SF()).toFixed(2)), p: SLOT_P.map(x => +(x * SF()).toFixed(2)) });
G['slots.play'] = (u, b) => {
  const k = bet(u, b.bet), r = [slotSym(), slotSym(), slotSym()];
  const m = r[0] === r[1] && r[1] === r[2] ? SLOT_T[r[0]] : r[0] === r[1] || r[0] === r[2] ? SLOT_P[r[0]] : r[1] === r[2] ? SLOT_P[r[1]] : 0;
  return { k, r, pay: pay(u, k * m * SF()) };
};
// Crash: P(crash point >= x) = (1 - edge) / x, so any target has RTP = 1 - edge
G['crash.play'] = (u, b) => {
  const t = Math.round(Math.min(1000, Math.max(1.01, +b.target || 2)) * 100) / 100, k = bet(u, b.bet);
  fp({ edge: ed('crash') });
  const cp = Math.max(1, Math.floor(100 * (1 - ed('crash')) / (1 - rf())) / 100);
  return { k, cp, target: t, pay: pay(u, cp >= t ? k * t : 0) };
};
// Manual Crash: the multiplier climbs in real time (x e^(CRASH_SPEED per second)). Press Cash out before it crashes.
// The crash point is decided on the server the moment the round starts: P(crash >= x) = (1 - edge) / x, so cashing out at
// any multiplier returns exactly 1 - edge (Manual Crash edge, see /setedge). Capped at 1000x. A crash at 1.00x is an instant bust.
const crashmMult = ms => Math.floor(Math.exp(CRASH_SPEED * ms / 1000) * 100) / 100;
G['crashm.start'] = (u, b) => {
  const old = S.get(u + 'c');
  if (old) { if (Date.now() < old.end) throw 'You already have a round running. Cash out first.'; S.delete(u + 'c'); if (!isF(u)) logRound(u, 'crashm', old.k, 0); } // an abandoned crashed round is a loss
  fp({ edge: ed('crashm') });
  const k = bet(u, b.bet), cp = Math.min(1000, Math.max(1, Math.floor(100 * (1 - ed('crashm')) / (1 - rf())) / 100)), t0 = Date.now();
  if (cp <= 1) return { k, crashed: true, cp: 1, pay: 0 }; // instant bust
  S.set(u + 'c', { k, cp, t0, end: t0 + Math.log(cp) / CRASH_SPEED * 1000 });
  return { k, t0, now: t0, speed: CRASH_SPEED, max: MAX_PAYOUT };
};
// Lets the page pick the round back up after a refresh. Never reveals the crash point while the round is live.
G['crashm.tick'] = u => {
  const g = S.get(u + 'c'); if (!g) return { none: true };
  const now = Date.now();
  if (now >= g.end) { S.delete(u + 'c'); return { crashed: true, cp: g.cp, k: g.k, pay: 0 }; }
  const m = crashmMult(now - g.t0);
  if (g.k * m >= MAX_PAYOUT) { S.delete(u + 'c'); return { m, cp: g.cp, k: g.k, pay: pay(u, g.k * m), auto: true }; } // hit the max payout: cashed out automatically
  return { active: true, m, t0: g.t0, now, k: g.k, speed: CRASH_SPEED, max: MAX_PAYOUT };
};
G['crashm.cash'] = u => {
  const g = S.get(u + 'c'); if (!g) throw 'No active round.';
  const now = Date.now(); S.delete(u + 'c');
  if (now >= g.end) return { crashed: true, cp: g.cp, k: g.k, pay: 0 };
  const m = crashmMult(now - g.t0);
  return { m, cp: g.cp, k: g.k, pay: pay(u, g.k * m) };
};
// Keno: pick 1 to 10 numbers out of 40, then 10 numbers are drawn. Four risk levels (Classic, Low, Medium, High), each with its own
// payout table by number of hits. The 10-pick tables are the fixed ones from your screenshots (about 99% back). Tables for fewer picks
// are calculated to return the same percentage, spread out differently for each risk level (Low = many small wins, High = rare big wins).
// If you set Keno's edge with /setedge (or EDGE_KENO), every table is scaled so the return is exactly 1 - edge. Top prizes are capped at 1000x.
const KN = 40, KD = 10, KMAXP = 10, KCAP = 1000;
const KRISKS = ['classic', 'low', 'medium', 'high'];
const KT10 = {
  classic: [0, 0, 0, 1.4, 2.25, 4.5, 8, 17, 50, 80, 100],
  low: [0, 0, 1.1, 1.2, 1.3, 1.8, 3.5, 13, 50, 250, 1000],
  medium: [0, 0, 0, 1.6, 2, 4, 7, 26, 100, 500, 1000],
  high: [0, 0, 0, 0, 3.5, 8, 13, 63, 500, 800, 1000],
};
const KLO = { classic: [0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], low: [0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], medium: [0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3], high: [0, 1, 2, 3, 3, 3, 4, 4, 4, 4, 4] }; // fewest hits that pay
const KSLOPE = { classic: 0, low: -0.3, medium: 0.35, high: 1.1 }; // how much of the return goes to the bigger hit counts
const comb = (n, k) => { if (k < 0 || k > n) return 0; let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; };
const kP = (n, h) => comb(KD, h) * comb(KN - KD, n - h) / comb(KN, n);
const KR = {}; for (const r of KRISKS) KR[r] = KT10[r].reduce((a, m, h) => a + kP(10, h) * m, 0); // return of each built-in 10-pick table
const kenoTable = (n, risk) => {
  const target = KNAT ? KR[risk] : 1 - ed('keno');
  if (n === 10) return KT10[risk].map(m => Math.min(KCAP, +(m * target / KR[risk]).toFixed(2)));
  const build = lo => { // spread the return over the hit counts from lo up; a hit count that would pay less than the bet is dropped
    const t = Array(n + 1).fill(0), w = h => Math.exp(KSLOPE[risk] * (h - lo));
    let budget = target, free = []; for (let h = lo; h <= n; h++) free.push(h);
    for (let it = 0; it < 12 && free.length; it++) {
      const sw = free.reduce((a, h) => a + w(h), 0); let capped = false;
      for (const h of free.slice()) if (budget * w(h) / sw / kP(n, h) > KCAP) { t[h] = KCAP; budget -= KCAP * kP(n, h); free.splice(free.indexOf(h), 1); capped = true; }
      if (!capped) { for (const h of free) t[h] = budget * w(h) / sw / kP(n, h); break; }
    }
    return t;
  };
  let lo = KLO[risk][n], t = build(lo);
  while (lo < n && t[lo] < 1) { lo++; t = build(lo); }
  return t.map(x => +x.toFixed(2));
};
G['keno.tables'] = () => ({ tables: Object.fromEntries(KRISKS.map(r => [r, Array.from({ length: KMAXP }, (_, i) => kenoTable(i + 1, r))])) });
G['keno.play'] = (u, b) => {
  const picks = [...new Set((Array.isArray(b.picks) ? b.picks : []).map(Number))].filter(x => Number.isInteger(x) && x >= 1 && x <= KN);
  if (picks.length < 1 || picks.length > KMAXP) throw `Pick between 1 and ${KMAXP} numbers.`;
  const risk = KRISKS.includes(String(b.risk).toLowerCase()) ? String(b.risk).toLowerCase() : 'classic';
  const k = bet(u, b.bet), pool = Array.from({ length: KN }, (_, i) => i + 1), draw = [];
  for (let i = 0; i < KD; i++) draw.push(pool.splice(rnd(pool.length), 1)[0]);
  const hits = picks.filter(x => draw.includes(x)).length, m = kenoTable(picks.length, risk)[hits] || 0;
  return { k, picks, draw, hits, m, risk, pay: pay(u, k * m) };
};
// Royal Jelly (Bee Swarm Simulator style): feed a Royal Jelly to a bee and it turns into a new one.
// Prizes: Rare 0.5x (70.36%), Epic 1.5x (28.09%), Legendary 5x (1.5%), Mythic 100x (0.05%). About 96% comes back (4% edge).
// Extras:
//  - Gifted bee (1 in 20) pays 2x on top, Mutated bee (1 in 500) pays 10x on top. Both together stack.
//  - Win streak: counts how many jellies in a row paid back at least your bet (display only, it never changes the odds).
// Every jelly is an independent roll, so a player can never know when a good one is "due" and there is no spot to bet big on.
// The exact return is worked out below, and every prize is scaled so the game returns exactly 1 - edge.
const JTIERS = [
  { r: 'Rare', w: 703629, m: 0.5, bees: ['Bomber', 'Brave', 'Bumble', 'Cool', 'Hasty', 'Looker', 'Rad', 'Rascal', 'Stubborn'] },
  { r: 'Epic', w: 280871, m: 1.5, bees: ['Bubble', 'Bucko', 'Commander', 'Demo', 'Exhausted', 'Fire', 'Frosty', 'Honey', 'Rage', 'Riley', 'Shocked'] },
  { r: 'Legendary', w: 15000, m: 5, bees: ['Baby', 'Carpenter', 'Demon', 'Diamond', 'Lion', 'Music', 'Ninja', 'Shy'] },
  { r: 'Mythic', w: 500, m: 100, bees: ['Buoyant', 'Fuzzy', 'Precise', 'Spicy', 'Tadpole', 'Vector'] },
];
const JGIFT_ODDS = 20, JMUT_ODDS = 500, JGIFT_X = 2, JMUT_X = 10; // gifted 1 in 20 pays 2x, mutated 1 in 500 pays 10x
const JW = JTIERS.reduce((a, t) => a + t.w, 0);
db.exec('create table if not exists jelly_meter(uid text primary key, meter integer not null default 0, streak integer not null default 0, best integer not null default 0)'); // "meter" is no longer used, the table only keeps the win streak
const JMEAN = JTIERS.reduce((a, t) => a + t.m * t.w, 0) / JW * (1 + (JGIFT_X - 1) / JGIFT_ODDS) * (1 + (JMUT_X - 1) / JMUT_ODDS); // average prize multiplier before scaling
const JF = () => (1 - ed('jelly')) / JMEAN;
const jStreak = u => db.prepare('select streak,best from jelly_meter where uid=?').get(u) || { streak: 0, best: 0 };
G['jelly.info'] = u => ({ tiers: JTIERS.map(t => ({ r: t.r, p: +(t.w / JW * 100).toFixed(3), m: +(t.m * JF()).toFixed(2) })), gx: JGIFT_X, mx: JMUT_X, go: JGIFT_ODDS, mo: JMUT_ODDS, cap: MAX_PAYOUT, ...jStreak(u) });
G['jelly.play'] = (u, b) => {
  const k = bet(u, b.bet), st = jStreak(u);
  let r = rnd(JW), ti = 0; for (; ti < JTIERS.length - 1; ti++) { if (r < JTIERS[ti].w) break; r -= JTIERS[ti].w; }
  const t = JTIERS[ti], bee = t.bees[rnd(t.bees.length)], gifted = rnd(JGIFT_ODDS) === 0, mutated = rnd(JMUT_ODDS) === 0;
  const m = +(t.m * JF() * (gifted ? JGIFT_X : 1) * (mutated ? JMUT_X : 1)).toFixed(2), p = pay(u, k * m);
  const streak = p >= k ? st.streak + 1 : 0, best = Math.max(st.best, streak);
  db.prepare('insert into jelly_meter(uid,meter,streak,best) values(?,0,?,?) on conflict(uid) do update set streak=excluded.streak,best=excluded.best').run(u, streak, best);
  return { k, tier: ti, bee, gifted, mutated, m, pay: p, streak, best };
};
// Baccarat: standard tableau. Exact odds for this deck are computed once, so every bet returns exactly 1 - edge.
const BVALS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0];
const bDraw = (x, y) => (y === null ? x <= 5 : x <= 2 || (x === 3 && y !== 8) || (x === 4 && y >= 2 && y <= 7) || (x === 5 && y >= 4 && y <= 7) || (x === 6 && y >= 6 && y <= 7));
const BP = (() => {
  let P = 0, B = 0, T = 0; const w = 1 / 13;
  const add = (p, b, x) => { if (p > b) P += x; else if (b > p) B += x; else T += x; };
  for (const a of BVALS) for (const b of BVALS) for (const c of BVALS) for (const d of BVALS) {
    const pt = (a + b) % 10, bt = (c + d) % 10, w4 = w ** 4;
    if (pt >= 8 || bt >= 8) { add(pt, bt, w4); continue; }
    if (pt <= 5) {
      for (const e of BVALS) {
        const p = (pt + e) % 10;
        if (bDraw(bt, e)) { for (const f of BVALS) add(p, (bt + f) % 10, w4 * w * w); } else add(p, bt, w4 * w);
      }
    } else if (bDraw(bt, null)) { for (const f of BVALS) add(pt, (bt + f) % 10, w4 * w); } else add(pt, bt, w4);
  }
  return { P, B, T };
})();
const BMf = () => { const e = ed('baccarat'); return { Player: (1 - e - BP.T) / BP.P, Banker: (1 - e - BP.T) / BP.B, Tie: (1 - e) / BP.T }; };
G['baccarat.play'] = (u, b) => {
  if (!['Player', 'Banker', 'Tie'].includes(b.pick)) throw 'Pick Player, Banker or Tie.';
  const k = bet(u, b.bet), d = () => rnd(13) + 1, v = c => (c > 9 ? 0 : c), t = h => h.reduce((a, c) => a + v(c), 0) % 10;
  const p = [d(), d()], bk = [d(), d()];
  if (t(p) < 8 && t(bk) < 8) {
    let p3 = null; if (t(p) <= 5) { p3 = d(); p.push(p3); }
    if (bDraw(t(bk), p3 === null ? null : v(p3))) bk.push(d());
  }
  const a = t(p), c = t(bk), r = a > c ? 'Player' : c > a ? 'Banker' : 'Tie';
  const m = b.pick === r ? BMf()[r] : (r === 'Tie' ? 1 : 0);
  return { k, p, bk, a, c, r, pay: pay(u, k * m) };
};
// Bloom Collector (bee-and-flowers game): the bee visits N flowers in a field and collects pollen from each.
// Payout = the average pollen value of the flowers visited, scaled so the return is exactly 1 - edge for every field and trip length.
const BLOOM = {
  Meadow:    { v: [0, 0.5, 1, 1.5, 3, 10],  p: [0.20, 0.25, 0.30, 0.15, 0.095, 0.005] },
  Sunflower: { v: [0, 0.5, 1, 2, 5, 25],    p: [0.35, 0.20, 0.20, 0.15, 0.09, 0.01] },
  Mountain:  { v: [0, 1, 3, 10, 50, 200],   p: [0.55, 0.20, 0.12, 0.08, 0.0475, 0.0025] },
};
for (const f of Object.values(BLOOM)) f.mean = f.v.reduce((a, v, i) => a + v * f.p[i], 0);
const bloomPick = f => { let r = rf(), i = 0; for (; i < f.p.length - 1; i++) { r -= f.p[i]; if (r < 0) break; } return i; };
G['bloom.play'] = (u, b) => {
  const f = BLOOM[b.field]; if (!f) throw 'Pick a field.';
  const n = [3, 5, 8, 12].includes(+b.trip) ? +b.trip : 0; if (!n) throw 'Pick how many flowers to collect.';
  const k = bet(u, b.bet), pos = [];
  while (pos.length < n) { const x = rnd(12); if (!pos.includes(x)) pos.push(x); }
  const sc = (1 - ed('bloom')) / f.mean, flowers = pos.map(p => { const t = bloomPick(f); return { pos: p, m: f.v[t] }; });
  const total = flowers.reduce((a, x) => a + x.m * sc, 0) / n;
  return { k, flowers, sc, pay: pay(u, k * total) };
};
// Santa's Wheel (Christmas special). 24 equal wedges, every wedge equally likely.
// Wedge multipliers are scaled so the return is exactly 1 - edge. Only open until the event ends.
const XMAS_START = Date.parse(E.XMAS_START || '2026-12-01T00:00:00Z'), XMAS_END = Date.parse(E.XMAS_END || '2027-01-01T00:00:00Z');
const WN = 24; // wedges on the wheel, all equally likely
const WHEEL = (() => { // smaller prizes than before (top prize 5x) and more empty wedges
  const base = [5, 3, 2, 2, 1.5, 1.5, 1, 1, 1, ...Array(5).fill(0.5), ...Array(10).fill(0)], w = Array(WN);
  base.forEach((m, i) => { w[(i * 5) % WN] = m; }); // same layout is drawn in the browser
  return w;
})();
const WMEAN = WHEEL.reduce((a, m) => a + m, 0) / WN;
const XF = () => (1 - ed('xmas')) / WMEAN;
G['xmas.play'] = (u, b) => {
  const now = Date.now();
  if (now < XMAS_START || now >= XMAS_END) throw "Santa's Wheel is only open during the Christmas event, which ends at New Year. See you next year!";
  const k = bet(u, b.bet), seg = rnd(WN);
  return { k, seg, pay: pay(u, k * WHEEL[seg] * XF()) };
};
// ---- More Christmas games (same event window as Santa's Wheel) ----
const xmasOpen = () => { const n = Date.now(); if (n < XMAS_START || n >= XMAS_END) throw 'This Christmas game is only open during the event, which ends at New Year. See you next year!'; };
// Beesmas Gift Drop: six wrapped gifts, pick one. Prize table is scaled so the return is exactly 1 - edge.
const GIFT = { v: [0, 0.5, 1, 2, 5, 25], p: [0.34, 0.22, 0.2, 0.15, 0.085, 0.005] };
const GIFT_MEAN = GIFT.v.reduce((a, v, i) => a + v * GIFT.p[i], 0);
const giftDraw = () => { let r = rf(), i = 0; for (; i < GIFT.p.length - 1; i++) { r -= GIFT.p[i]; if (r < 0) break; } return GIFT.v[i]; };
G['gift.play'] = (u, b) => {
  xmasOpen();
  const pick = Math.floor(+b.pick); if (!(pick >= 0 && pick < 6)) throw 'Pick a gift.';
  const k = bet(u, b.bet), sc = (1 - ed('gift')) / GIFT_MEAN, gifts = Array.from({ length: 6 }, giftDraw);
  return { k, pick, gifts, sc, pay: pay(u, k * gifts[pick] * sc) };
};
// Beesmas Tree Climb: 8 branches, 3 ornaments each and one is coal. Climb as far as you dare and cash out any time.
const TM = n => (1 - ed('tree')) * Math.pow(1.5, n); // survival chance per branch is 2/3, so every cash-out point returns exactly 1 - edge
G['tree.start'] = (u, b) => { xmasOpen(); const k = bet(u, b.bet); S.set(u + 't', { k, n: 0, coal: rnd(3) }); return { k }; };
G['tree.pick'] = (u, b) => {
  const g = S.get(u + 't'); if (!g) throw 'No active climb.';
  const i = Math.floor(+b.i); if (!(i >= 0 && i < 3)) throw 'Pick an ornament.';
  if (i === g.coal) { S.delete(u + 't'); return { coal: g.coal, level: g.n, k: g.k, pay: 0 }; }
  g.n++; g.coal = rnd(3);
  const m = TM(g.n), w = Math.min(g.k * m, 10000);
  if (g.n === 8) { S.delete(u + 't'); return { safe: i, done: true, level: 8, m, k: g.k, pay: pay(u, w) }; }
  return { safe: i, level: g.n, m, cash: Math.floor(w), k: g.k };
};
G['tree.cash'] = u => {
  const g = S.get(u + 't'); if (!g || !g.n) throw 'Climb at least one branch first.';
  S.delete(u + 't'); const m = TM(g.n);
  return { done: true, level: g.n, m, k: g.k, pay: pay(u, Math.min(g.k * m, 10000)) };
};

// Hi-Lo with a streak: keep guessing higher or lower and cash out any time. Ties lose.
// Cash-out multiplier = (1 - hilo edge) x (1 / chance of every guess made), so every cash-out point returns exactly 1 - hilo edge.
const hiloOffer = g => { const ph = (13 - g.c) / 13, pl = (g.c - 1) / 13; return { hi: ph ? +((1 - ed('hilo')) * g.prod / ph).toFixed(2) : 0, lo: pl ? +((1 - ed('hilo')) * g.prod / pl).toFixed(2) : 0 }; };
G['hilo.start'] = (u, b) => { const k = bet(u, b.bet), g = { k, c: rnd(13) + 1, prod: 1, n: 0 }; S.set(u + 'h', g); return { k, c: g.c, ...hiloOffer(g) }; };
G['hilo.guess'] = (u, b) => {
  const g = S.get(u + 'h'); if (!g) throw 'No active round.';
  const hi = b.dir === 'high', p = hi ? (13 - g.c) / 13 : (g.c - 1) / 13;
  if (!p) throw 'That guess is impossible. Pick the other way.';
  const prev = g.c; let n = rnd(13) + 1, w = hi ? n > prev : n < prev;
  if (!w) { S.delete(u + 'h'); return { k: g.k, c: prev, n, lost: true, streak: g.n, pay: 0 }; }
  g.prod /= p; g.n++; g.c = n;
  const m = (1 - ed('hilo')) * g.prod;
  if (g.k * m >= 10000) { S.delete(u + 'h'); return { k: g.k, c: prev, n, done: true, streak: g.n, m, pay: pay(u, 10000) }; }
  return { k: g.k, c: prev, n, streak: g.n, m, cash: Math.floor(g.k * m), ...hiloOffer(g) };
};
G['hilo.cash'] = u => {
  const g = S.get(u + 'h'); if (!g || !g.n) throw 'Guess correctly at least once first.';
  S.delete(u + 'h'); const m = (1 - ed('hilo')) * g.prod;
  return { k: g.k, streak: g.n, m, done: true, pay: pay(u, Math.min(g.k * m, 10000)) };
};
// Avoid the Bomb (mines): multiplier = (1 - edge) x fair odds, max win 10,000
const MM = (c, s) => { let m = 1 - ed('mines'); for (let i = 0; i < s; i++) m *= (25 - i) / (25 - c - i); return m; };
G['mines.start'] = (u, b) => {
  const c = Math.min(24, Math.max(1, b.mines | 0)), k = bet(u, b.bet), P = [];
  while (P.length < c) { const n = rnd(25); if (!P.includes(n)) P.push(n); }
  S.set(u + 'm', { k, c, P, R: [] }); return { k };
};
G['mines.pick'] = (u, b) => {
  const g = S.get(u + 'm'), i = b.i; if (!g) throw 'No active round.';
  if (!Number.isInteger(i) || i < 0 || i > 24 || g.R.includes(i)) throw 'Invalid tile.';
  if (g.P.includes(i)) { S.delete(u + 'm'); return { bomb: true, P: g.P, k: g.k, pay: 0, _m: { c: g.c, R: g.R, P: g.P, out: 'Hit a bomb', hit: i } }; }
  g.R.push(i); const m = MM(g.c, g.R.length), w = Math.min(g.k * m, 10000);
  if (w >= 10000 || g.R.length === 25 - g.c) { S.delete(u + 'm'); return { safe: i, done: true, m, k: g.k, pay: pay(u, w), _m: { c: g.c, R: g.R, P: g.P, out: 'Max win reached' } }; }
  return { safe: i, m, cash: Math.floor(w), k: g.k };
};
G['mines.cash'] = u => {
  const g = S.get(u + 'm'); if (!g || !g.R.length) throw 'Nothing to cash out yet.';
  S.delete(u + 'm'); const m = MM(g.c, g.R.length);
  return { done: true, m, k: g.k, pay: pay(u, Math.min(g.k * m, 10000)), _m: { c: g.c, R: g.R, P: g.P, out: 'Cashed out' } };
};
// Blackjack: dealer stands on 17. Blackjack pays 3:2 and the house edge is taken off every win.
// Double on any first two cards (also after a split) and split a pair once, all inside the same bet.
const dc = () => ({ r: RK[rnd(13)], s: ST[rnd(4)] });
const val = h => { let t = 0, a = 0; h.forEach(c => { if (c.r === 'A') { a++; t += 11; } else t += isNaN(c.r) ? 10 : +c.r; }); while (t > 21 && a > 0) { t -= 10; a--; } return t; };
const cv = c => (c.r === 'A' ? 11 : isNaN(c.r) ? 10 : +c.r);
const bjG = u => { const g = S.get(u + 'b'); if (!g) throw 'No active hand.'; return g; };
const bjCan = g => { const h = g.h[g.i]; return { dbl: h.c.length === 2 && bal(g.u) >= h.k, split: g.h.length === 1 && h.c.length === 2 && cv(h.c[0]) === cv(h.c[1]) && bal(g.u) >= h.k }; };
const bjShow = g => ({ hands: g.h.map(x => x.c), bets: g.h.map(x => x.k), cur: g.i, d: [g.d[0], null], k: g.h.reduce((a, x) => a + x.k, 0), p: g.h[g.i].c, can: bjCan(g) });
function bjSettle(u, g, natural) {
  S.delete(u + 'b');
  if (!natural && g.h.some(h => val(h.c) <= 21)) {
    const play = () => { while (val(g.d) < 17) g.d.push(dc()); }, wins = () => g.h.some(h => { const pv = val(h.c), dv0 = val(g.d); return pv <= 21 && (dv0 > 21 || pv > dv0); });
    play();
  }
  const dv = val(g.d); let total = 0, k = 0;
  const res = g.h.map(h => {
    const pv = val(h.c); k += h.k; let r;
    if (natural) r = dv === 21 ? 'push' : 'bj';
    else if (pv > 21) r = 'bust'; else if (dv > 21 || pv > dv) r = 'win'; else if (pv === dv) r = 'push'; else r = 'lose';
    total += h.k * ({ bj: 1 + 1.5 * (1 - ed('bj')), win: 2 - ed('bj'), push: 1 }[r] || 0); return r;
  });
  return { hands: g.h.map(x => x.c), bets: g.h.map(x => x.k), d: g.d, res, r: res.length === 1 ? res[0] : 'split', p: g.h[0].c, k, pay: pay(u, total) };
}
function bjNext(u, g) { // move to the next unfinished hand, or let the dealer play
  while (g.i < g.h.length && (g.h[g.i].done || val(g.h[g.i].c) >= 21)) g.i++;
  return g.i >= g.h.length ? bjSettle(u, g, false) : bjShow(g);
}
G['bj.start'] = (u, b) => {
  const k = bet(u, b.bet), g = { u, d: [dc(), dc()], h: [{ c: [dc(), dc()], k, done: false }], i: 0 };
  S.set(u + 'b', g);
  return val(g.h[0].c) === 21 ? bjSettle(u, g, true) : bjShow(g);
};
G['bj.hit'] = u => { const g = bjG(u); g.h[g.i].c.push(dc()); return bjNext(u, g); };
G['bj.stand'] = u => { const g = bjG(u); g.h[g.i].done = true; return bjNext(u, g); };
G['bj.double'] = u => {
  const g = bjG(u), h = g.h[g.i]; if (!bjCan(g).dbl) throw 'You can only double on your first two cards, with enough coins.';
  bet(u, h.k, 1); h.k *= 2; h.c.push(dc()); h.done = true; return bjNext(u, g);
};
G['bj.split'] = u => {
  const g = bjG(u), h = g.h[g.i]; if (!bjCan(g).split) throw 'You can only split a pair (once), with enough coins.';
  bet(u, h.k, 1);
  const aces = h.c[0].r === 'A', h2 = { c: [h.c[1], dc()], k: h.k, done: aces };
  h.c = [h.c[0], dc()]; if (aces) h.done = true; g.h.push(h2); return bjNext(u, g);
};

/* ---------- coinflip PvP: winner takes the pot minus the house edge ---------- */
db.exec(`create table if not exists pvp(id integer primary key autoincrement,creator text,cname text,bet integer,side text,joiner text,jname text,result text,winner text,pot integer,status text default 'open',cseen integer default 0,ts integer)`);
G['pvp.list'] = u => {
  db.prepare("select * from pvp where status='open' and ts<?").all(Date.now() - 18e5).forEach(r => { // refund stale challenges after 30 min
    db.prepare("update pvp set status='cancelled' where id=?").run(r.id); adj(r.creator, r.bet, 'pvp_refund'); q.wag.run(-r.bet, r.creator); q.rk.run(-r.bet * RAKEBACK, r.creator);
  });
  const open = db.prepare("select id,cname,bet,side,creator from pvp where status='open' order by id desc limit 30").all()
    .map(r => ({ id: r.id, name: r.cname, bet: r.bet, side: r.side, mine: r.creator === u }));
  const fin = db.prepare("select * from pvp where status='done' and creator=? and cseen=0").all(u);
  fin.forEach(r => db.prepare('update pvp set cseen=1 where id=?').run(r.id));
  return { open, fin: fin.map(r => ({ id: r.id, opp: r.jname, bet: r.bet, side: r.side, result: r.result, won: r.winner === u, pay: r.winner === u ? r.pot : 0 })) };
};
G['pvp.create'] = (u, b) => {
  if (!['Heads', 'Tails'].includes(b.side)) throw 'Pick heads or tails.';
  if (db.prepare("select count(*) c from pvp where status='open' and creator=?").get(u).c >= 3) throw 'You already have 3 open challenges. Cancel one first.';
  const k = bet(u, b.bet);
  db.prepare('insert into pvp(creator,cname,bet,side,ts) values(?,?,?,?,?)').run(u, q.get.get(u).name, k, b.side, Date.now());
  return { k };
};
G['pvp.cancel'] = (u, b) => {
  const r = db.prepare("select * from pvp where id=? and creator=? and status='open'").get(+b.id, u);
  if (!r) throw 'Challenge not found.';
  db.prepare("update pvp set status='cancelled' where id=?").run(r.id); adj(u, r.bet, 'pvp_refund'); q.wag.run(-r.bet, u); q.rk.run(-r.bet * RAKEBACK, u); return {};
};
G['pvp.join'] = (u, b) => {
  const r = db.prepare("select * from pvp where id=? and status='open'").get(+b.id);
  if (!r) throw 'That challenge is gone.';
  if (r.creator === u) throw 'You cannot join your own challenge.';
  bet(u, r.bet, 1);
  const res = rnd(2) ? 'Tails' : 'Heads', win = res === r.side ? r.creator : u, pot = Math.floor(2 * r.bet * (1 - ed('pvp')));
  db.prepare("update pvp set status='done',joiner=?,jname=?,result=?,winner=?,pot=? where id=?").run(u, q.get.get(u).name, res, win, pot, r.id);
  adj(win, pot, 'pvp_win'); logRound(r.creator, 'pvp', r.bet, win === r.creator ? pot : 0); // the joiner's round is logged by the API handler
  return { k: r.bet, pay: win === u ? pot : 0, res, opp: r.cname, won: win === u };
};

/* ---------- round history (real-coin rounds only; free play is never recorded) ---------- */
db.exec(`create table if not exists rounds(ts integer,uid text,game text,bet integer,pay integer); create index if not exists rounds_u on rounds(uid,ts)`);
const logRound = (uid, game, b, p) => { try { db.prepare('insert into rounds values(?,?,?,?,?)').run(Date.now(), uid, game, b, p); } catch (e) { console.error('History error:', e.message); } };

/* ---------- player stats from the ledger ---------- */
function playerStats(id) {
  const r = db.prepare(`select
      coalesce(-sum(case when why='bet' then delta end),0) as bets,
      coalesce(sum(case when why='pvp_refund' then delta end),0) as refunds,
      coalesce(sum(case when why in ('win','pvp_win') then delta end),0) as won,
      coalesce(sum(case when why='rakeback' then delta end),0) as rake,
      coalesce(sum(case when why='wager_adjust' then delta end),0) as adj,
      count(case when why='bet' then 1 end) as rounds
    from ledger where uid=?`).get(id);
  return { wagered: r.bets - r.refunds + r.adj, won: r.won, rake: r.rake, rounds: r.rounds };
}


/* ---------- discord bot ---------- */
const bot = new Client({ intents: [GatewayIntentBits.Guilds, GatewayIntentBits.GuildMembers, GatewayIntentBits.GuildInvites] });
async function isAdmin(id) {
  try { const m = await (await bot.guilds.fetch(GUILD)).members.fetch(id); return m.permissions.has(PermissionFlagsBits.Administrator); }
  catch { return false; }
}

/* ---------- tickets: deposit / withdraw ----------
   /ticketpanel posts a message with a Deposit and a Withdraw button. A button asks two questions, then opens a private
   ticket channel in the matching category and writes a log to the logs channel.
   The IDs can be changed in .env (TICKET_PANEL_CHANNEL_ID, TICKET_LOG_CHANNEL_ID, TICKET_DEPOSIT_CATEGORY_ID,
   TICKET_WITHDRAW_CATEGORY_ID, and optionally TICKET_STAFF_ROLE_ID). */
const TK = {
  panel: E.TICKET_PANEL_CHANNEL_ID || '1558777784283963574',
  logs: E.TICKET_LOG_CHANNEL_ID || '1569084939339694230',
  dep: E.TICKET_DEPOSIT_CATEGORY_ID || '1571121618187452457',
  wd: E.TICKET_WITHDRAW_CATEGORY_ID || '1571121836421414962',
  staff: E.TICKET_STAFF_ROLE_ID || '1558577436860354703', // pinged (and given access) whenever a ticket is created. A role ID or a user ID both work.
};
const tkKind = k => (k === 'dep' ? 'Deposit' : 'Withdraw');
async function tkLog(guild, embed) {
  const ch = await guild.channels.fetch(TK.logs).catch(() => null);
  if (ch && ch.isTextBased()) await ch.send({ embeds: [embed] }).catch(e => console.error('ticket log failed:', e.message));
  else console.error('ticket log channel not found:', TK.logs);
}
async function postTicketPanel(guild) {
  const ch = await guild.channels.fetch(TK.panel).catch(() => null);
  if (!ch || !ch.isTextBased()) throw `I can't find the panel channel (${TK.panel}). Check the ID and that I can see that channel.`;
  const embed = new EmbedBuilder().setTitle('Deposit / Withdraw').setColor(0xffd23f)
    .setDescription('Press **Deposit** or **Withdraw** to open a ticket. You will be asked two quick questions, then a staff member will help you in your own private channel.');
  const row = new ActionRowBuilder().addComponents(
    new ButtonBuilder().setCustomId('tk_dep').setLabel('Deposit').setStyle(ButtonStyle.Success),
    new ButtonBuilder().setCustomId('tk_wd').setLabel('Withdraw').setStyle(ButtonStyle.Primary));
  await ch.send({ embeds: [embed], components: [row] });
  return ch;
}
const tkModal = kind => new ModalBuilder().setCustomId('tkm_' + kind).setTitle(tkKind(kind) + ' ticket').addComponents(
  new ActionRowBuilder().addComponents(new TextInputBuilder().setCustomId('rb').setLabel('What is your roblox username?').setStyle(TextInputStyle.Paragraph).setRequired(true).setMaxLength(100).setPlaceholder('Type your message here...')),
  new ActionRowBuilder().addComponents(new TextInputBuilder().setCustomId('what').setLabel(`What would you like to ${kind === 'dep' ? 'deposit' : 'withdraw'}?`).setStyle(TextInputStyle.Paragraph).setRequired(true).setMaxLength(500).setPlaceholder('Type your message here...')));
async function handleTicket(i) {
  try {
    if (i.isButton() && (i.customId === 'tk_dep' || i.customId === 'tk_wd')) return await i.showModal(tkModal(i.customId === 'tk_dep' ? 'dep' : 'wd'));
    if (i.isModalSubmit() && i.customId.startsWith('tkm_')) {
      const kind = i.customId.slice(4) === 'wd' ? 'wd' : 'dep', parent = kind === 'dep' ? TK.dep : TK.wd, guild = i.guild;
      const rb = i.fields.getTextInputValue('rb').trim(), what = i.fields.getTextInputValue('what').trim();
      await i.deferReply({ flags: 64 });
      const have = guild.channels.cache.find(c => c.parentId === parent && typeof c.topic === 'string' && c.topic.startsWith('ticket:' + i.user.id + ':'));
      if (have) return await i.editReply(`You already have an open ${tkKind(kind).toLowerCase()} ticket: ${have}`);
      const name = (kind === 'dep' ? 'deposit-' : 'withdraw-') + (i.user.username.toLowerCase().replace(/[^a-z0-9]/g, '').slice(0, 20) || 'user');
      const ch = await guild.channels.create({ name, type: ChannelType.GuildText, parent, topic: `ticket:${i.user.id}:${kind}` });
      await ch.permissionOverwrites.edit(guild.roles.everyone, { ViewChannel: false });
      await ch.permissionOverwrites.edit(i.user, { ViewChannel: true, SendMessages: true, ReadMessageHistory: true, AttachFiles: true });
      const staffIsRole = !!TK.staff && guild.roles.cache.has(TK.staff);
      const staffPing = TK.staff ? (staffIsRole ? `<@&${TK.staff}>` : `<@${TK.staff}>`) : '';
      if (TK.staff) {
        try { await ch.permissionOverwrites.edit(staffIsRole ? TK.staff : await guild.members.fetch(TK.staff), { ViewChannel: true, SendMessages: true, ReadMessageHistory: true, AttachFiles: true }); }
        catch (e) { console.error('could not give the staff ID access to the ticket:', e.message); }
      }
      const embed = new EmbedBuilder().setTitle(`${tkKind(kind)} ticket`).setColor(kind === 'dep' ? 0x2ecc71 : 0x5865f2)
        .addFields({ name: 'Roblox username', value: rb.slice(0, 1000) }, { name: `What they want to ${kind === 'dep' ? 'deposit' : 'withdraw'}`, value: what.slice(0, 1000) }, { name: 'Opened by', value: `<@${i.user.id}>` });
      const close = new ActionRowBuilder().addComponents(new ButtonBuilder().setCustomId('tk_close').setLabel('Close ticket').setStyle(ButtonStyle.Danger));
      await ch.send({ content: `${staffPing} new ${tkKind(kind).toLowerCase()} ticket from <@${i.user.id}>`.trim(), embeds: [embed], components: [close], allowedMentions: { users: staffIsRole || !TK.staff ? [i.user.id] : [i.user.id, TK.staff], roles: staffIsRole ? [TK.staff] : [] } });
      await i.editReply(`Your ticket is open: ${ch}`);
      await tkLog(guild, new EmbedBuilder().setTitle(`${tkKind(kind)} ticket opened`).setColor(0x2ecc71).setTimestamp()
        .addFields({ name: 'User', value: `<@${i.user.id}> (${i.user.username})` }, { name: 'Roblox username', value: rb.slice(0, 1000) }, { name: kind === 'dep' ? 'Deposit' : 'Withdraw', value: what.slice(0, 1000) }, { name: 'Channel', value: `${ch}` }));
      return;
    }
    if (i.isButton() && i.customId === 'tk_close') {
      const ch = i.channel, m = typeof ch.topic === 'string' && ch.topic.match(/^ticket:(\d+):(dep|wd)$/);
      if (!m) return await i.reply({ content: 'This is not a ticket channel.', flags: 64 });
      if (m[1] !== i.user.id && !i.memberPermissions?.has(PermissionFlagsBits.Administrator) && !(TK.staff && (i.user.id === TK.staff || i.member?.roles?.cache?.has(TK.staff)))) return await i.reply({ content: 'Only staff or the person who opened the ticket can close it.', flags: 64 });
      await i.reply('Closing this ticket in 5 seconds...');
      await tkLog(i.guild, new EmbedBuilder().setTitle(`${tkKind(m[2])} ticket closed`).setColor(0xe74c3c).setTimestamp()
        .addFields({ name: 'Opened by', value: `<@${m[1]}>` }, { name: 'Closed by', value: `<@${i.user.id}> (${i.user.username})` }, { name: 'Channel', value: `#${ch.name}` }));
      setTimeout(() => ch.delete('Ticket closed').catch(e => console.error('ticket delete failed:', e.message)), 5000);
    }
  } catch (e) {
    console.error('ticket error:', e);
    const msg = 'Something went wrong opening the ticket. Please tell a staff member. (The bot needs the Manage Channels permission.)';
    if (i.deferred || i.replied) i.editReply(msg).catch(() => {}); else i.reply({ content: msg, flags: 64 }).catch(() => {});
  }
}
/* ---------- invite tracking ----------
   /invitelink gives each member their own permanent invite link. When someone joins through it, the owner is credited.
   Every INVITE_EVERY invites (default 4) the owner gets INVITE_REWARD coins (default 50). Each person only counts once,
   so leaving and rejoining does not give extra invites. Needs the "Server Members Intent" switched on in the Developer
   Portal and the bot needs the "Manage Server" permission so it can see invite uses. */
const INV_GUILD = '1558576878359683164';
const INV_EVERY = +E.INVITE_EVERY || 4, INV_REWARD = +E.INVITE_REWARD || 50;
db.exec(`create table if not exists invite_codes(code text primary key, uid text not null);
create table if not exists invite_joins(member text primary key, inviter text not null, code text, ts integer);
create table if not exists invite_paid(uid text primary key, blocks integer not null default 0)`);
const inviteCache = new Map(); // code -> uses we last saw
const invCount = uid => db.prepare('select count(*) n from invite_joins where inviter=?').get(uid).n;
function payInviteRewards(uid, name) { // pays every finished group of INV_EVERY invites that has not been paid yet
  const blocks = Math.floor(invCount(uid) / INV_EVERY);
  const paid = db.prepare('select blocks from invite_paid where uid=?').get(uid)?.blocks || 0;
  if (blocks <= paid) return 0;
  const coins = (blocks - paid) * INV_REWARD;
  db.transaction(() => {
    user(uid, name || 'unknown'); adj(uid, coins, 'invite_reward');
    db.prepare('insert into invite_paid(uid,blocks) values(?,?) on conflict(uid) do update set blocks=excluded.blocks').run(uid, blocks);
  })();
  return coins;
}
async function cacheInvites(guild) {
  const inv = await guild.invites.fetch(); inviteCache.clear();
  inv.forEach(x => inviteCache.set(x.code, x.uses || 0));
}
bot.once('ready', async () => {
  try { await cacheInvites(await bot.guilds.fetch(INV_GUILD)); console.log('Invite tracking ready (' + inviteCache.size + ' invites)'); }
  catch (e) { console.log('Invite tracking could not start. Give the bot the Manage Server permission. ' + (e.message || e)); }
});
bot.on('inviteCreate', inv => { if (inv.guild?.id === INV_GUILD) inviteCache.set(inv.code, inv.uses || 0); });
bot.on('inviteDelete', inv => { if (inv.guild?.id === INV_GUILD) inviteCache.delete(inv.code); });
bot.on('guildMemberAdd', async m => {
  if (m.guild.id !== INV_GUILD || m.user.bot) return;
  try {
    const all = await m.guild.invites.fetch();
    let used = null;
    all.forEach(x => { if (!used && (x.uses || 0) > (inviteCache.get(x.code) || 0)) used = x; inviteCache.set(x.code, x.uses || 0); });
    if (!used) return;
    // invites made by /invitelink belong to the member who asked for them; other invites belong to whoever made them
    const inviter = db.prepare('select uid from invite_codes where code=?').get(used.code)?.uid || (used.inviter && !used.inviter.bot ? used.inviter.id : null);
    if (!inviter || inviter === m.id) return;
    const r = db.prepare('insert or ignore into invite_joins(member,inviter,code,ts) values(?,?,?,?)').run(m.id, inviter, used.code, Date.now());
    if (!r.changes) return; // this person was already counted once
    const iu = await bot.users.fetch(inviter).catch(() => null);
    const won = payInviteRewards(inviter, iu?.username);
    if (iu) {
      const n = invCount(inviter);
      iu.send(`🎉 **${m.user.username}** joined with your invite! You now have **${n}** invite${n === 1 ? '' : 's'}.` + (won ? ` You earned **${won.toLocaleString()}** coins!` : ` ${INV_EVERY - (n % INV_EVERY)} more for ${INV_REWARD} coins.`)).catch(() => {});
    }
  } catch (e) { console.log('Invite tracking error: ' + (e.message || e)); }
});

const cmds = [
  new SlashCommandBuilder().setName('deposit').setDescription('Deposit coins into a member\'s balance (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator)
    .addUserOption(o => o.setName('user').setDescription('Who gets the coins').setRequired(true))
    .addIntegerOption(o => o.setName('amount').setDescription('How many coins').setRequired(true).setMinValue(1).setMaxValue(10000000)),
    new SlashCommandBuilder().setName('balance').setDescription('Check your coins'),
  new SlashCommandBuilder().setName('invitelink').setDescription(`Get your personal invite link. Every ${INV_EVERY} people who join with it earns you ${INV_REWARD} coins`),
  new SlashCommandBuilder().setName('wagered').setDescription('See how many coins a player has wagered in total')
    .addUserOption(o => o.setName('user').setDescription('Player (default: you)')),
  new SlashCommandBuilder().setName('rakeback').setDescription(`Claim your rakeback (${+(RAKEBACK * 100).toFixed(2)}% of everything you wager)`),
  new SlashCommandBuilder().setName('removewagered').setDescription('Remove wagered amount (and its rakeback) from a player (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator)
    .addUserOption(o => o.setName('user').setDescription('Player').setRequired(true))
    .addIntegerOption(o => o.setName('amount').setDescription('Wagered amount to remove').setRequired(true).setMinValue(1).setMaxValue(1000000000)),
  new SlashCommandBuilder().setName('stats').setDescription('See how much a player has wagered, won back and lost')
    .addUserOption(o => o.setName('user').setDescription('Player (administrators only; default: you)')),
  new SlashCommandBuilder().setName('leaderboard').setDescription('Top 10 players by total wagered'),
new SlashCommandBuilder().setName('link').setDescription('Get the current casino website link'),
  new SlashCommandBuilder().setName('withdraw').setDescription('Remove coins from a member (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator)
    .addUserOption(o => o.setName('user').setDescription('Who loses the coins').setRequired(true))
    .addIntegerOption(o => o.setName('amount').setDescription('How many coins to remove').setRequired(true).setMinValue(1).setMaxValue(10000000)),
  new SlashCommandBuilder().setName('setedge').setDescription('Set the house edge of a game (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator)
    .addStringOption(o => o.setName('game').setDescription('Which game').setRequired(true).addChoices({ name: 'ALL GAMES', value: 'all' }, ...Object.entries(GAME_NAMES).map(([v, n]) => ({ name: n, value: v }))))
    .addNumberOption(o => o.setName('percent').setDescription('House edge in percent, e.g. 12.5').setRequired(true).setMinValue(0).setMaxValue(50)),
  new SlashCommandBuilder().setName('ticketpanel').setDescription('Post the Deposit / Withdraw ticket buttons (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator),
  new SlashCommandBuilder().setName('setodds').setDescription('Set the payout and the win rate together (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator)
    .addStringOption(o => o.setName('game').setDescription('Which game').setRequired(true).addChoices({ name: 'Coinflip', value: 'coin' }, { name: 'Dice', value: 'dice' }))
    .addNumberOption(o => o.setName('payout').setDescription('What a win pays, e.g. 1.96 pays 196 on a 100 bet').setMinValue(1.01).setMaxValue(10))
    .addNumberOption(o => o.setName('winrate').setDescription('Win chance in percent, 1 to 50 (e.g. 50)').setMinValue(1).setMaxValue(50)),
  new SlashCommandBuilder().setName('edgenormal').setDescription('Coinflip and Crash back to the normal house edge, no extra (admins only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator),
  new SlashCommandBuilder().setName('edgezero').setDescription('Set the house edge of EVERY game to 0% (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator),
  new SlashCommandBuilder().setName('edges').setDescription('Show the house edge of every game (administrators only)').setDefaultMemberPermissions(PermissionFlagsBits.Administrator),
  new SlashCommandBuilder().setName('resetedges').setDescription('Go back to the .env / default house edges (administrators only)')
    .setDefaultMemberPermissions(PermissionFlagsBits.Administrator),
];
bot.once('ready', async () => {
  await new REST().setToken(E.BOT_TOKEN).put(Routes.applicationGuildCommands(E.CLIENT_ID, GUILD), { body: cmds.map(c => c.toJSON()) });
  console.log('Bot ready as ' + bot.user.tag);
});
bot.on('interactionCreate', async i => {
  if (i.isButton() || i.isModalSubmit()) return handleTicket(i);
  if (!i.isChatInputCommand()) return;
  if (i.commandName === 'invitelink') {
    await i.deferReply({ flags: 64 });
    try {
      user(i.user.id, i.user.username);
      let code = db.prepare('select code from invite_codes where uid=?').get(i.user.id)?.code;
      if (code && !(await i.guild.invites.fetch(code).catch(() => null))) code = null; // old link was deleted, make a new one
      if (!code) {
        const ch = E.INVITE_CHANNEL_ID || (i.channel?.isThread?.() ? i.guild.systemChannelId : i.channelId);
        const inv = await i.guild.invites.create(ch, { maxAge: 0, maxUses: 0, unique: true, reason: `Invite link for ${i.user.username}` });
        code = inv.code; inviteCache.set(code, 0);
        db.prepare('insert or replace into invite_codes(code,uid) values(?,?)').run(code, i.user.id);
      }
      const n = invCount(i.user.id), into = n % INV_EVERY, earned = Math.floor(n / INV_EVERY) * INV_REWARD;
      return i.editReply({ content: `🔗 **Your invite link:** https://discord.gg/${code}\n\n` +
        `Every **${INV_EVERY}** people who join with it earns you **${INV_REWARD}** coins.\n` +
        `👥 Invites so far: **${n}**\n💰 Coins earned from invites: **${earned.toLocaleString()}**\n` +
        `📈 Progress: **${into}/${INV_EVERY}** (${INV_EVERY - into} more for the next ${INV_REWARD} coins)` });
    } catch (e) {
      return i.editReply({ content: 'I could not create your invite link. I need the **Create Invite** and **Manage Server** permissions.' });
    }
  }
  if (i.commandName === 'ticketpanel') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can post the ticket panel.', flags: 64 });
    try { const ch = await postTicketPanel(i.guild); return i.reply({ content: `Ticket panel posted in ${ch}.`, flags: 64 }); }
    catch (e) { return i.reply({ content: typeof e === 'string' ? e : 'I could not post the panel. I need permission to send messages in that channel.', flags: 64 }); }
  }
  if (i.commandName === 'setedge') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can change the house edge.', flags: 64 });
    const g = i.options.getString('game'), x = i.options.getNumber('percent') / 100;
    if (g === 'all') Object.keys(GAME_NAMES).forEach(k => setEdge(k, x)); else setEdge(g, x);
    return i.reply({ content: g === 'all' ? `House edge of **every game** is now **${pct(ed('coin'))}**.` : `House edge of **${GAME_NAMES[g]}** is now **${pct(ed(g))}**.${g === 'coin' ? ` Players now win **${pct(coinWinChance())}** of flips (payout stays 2x).` : ` Players get ${pct(1 - ed(g))} back on average.`}`, flags: 64 });
  }
  if (i.commandName === 'setodds') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can change the odds.', flags: 64 });
    const g = i.options.getString('game'), p = i.options.getNumber('payout'), wp = i.options.getNumber('winrate');
    if (p === null && wp === null) return i.reply({ content: 'Give a payout, a win rate, or both.', flags: 64 });
    const cur = oddsOf(g), np = p ?? cur.p, nw = wp === null ? cur.w : wp / 100;
    if (np * nw > 1) return i.reply({ content: `That would pay players back **${pct(np * nw)}** (more than 100%), so the house would lose money. Lower the payout or the win rate.`, flags: 64 });
    const o = setOdds(g, np, nw);
    return i.reply({ content: `**${GAME_NAMES[g]}**: a win pays **${+o.p.toFixed(3)}x** and players win **${pct(o.w)}** of the time. They get **${pct(o.p * o.w)}** back on average, so the house edge is **${pct(1 - o.p * o.w)}**.`, flags: 64 });
  }
  if (i.commandName === 'edgenormal' || i.commandName === 'edgezero') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can change the house edge.', flags: 64 });
    if (i.commandName === 'edgezero') { Object.keys(GAME_NAMES).forEach(k => setEdge(k, 0)); return i.reply({ content: 'House edge is now **0%** on every game. Use **/edgenormal** or **/resetedges** to bring it back.', flags: 64 }); }
    ['coin', 'crash', 'crashm'].forEach(k => setEdge(k, EDGE));
    return i.reply({ content: `Coinflip, Crash and Manual Crash are back to the normal house edge: **${pct(EDGE)}**.`, flags: 64 });
  }
  if (i.commandName === 'resetedges') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can change the house edge.', flags: 64 });
    db.prepare("delete from settings where k like 'edge:%' or k like 'odds:%'").run(); loadEdges(); loadOdds();
    return i.reply({ content: 'House edges are back to the .env / default values. Use **/edges** to see them.', flags: 64 });
  }
  if (i.commandName === 'edges') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can see the house edges.', flags: 64 });
    return i.reply({ content: '**House edge per game**\n' + Object.entries(GAME_NAMES).map(([k, n]) => `${n}: **${k === 'keno' && KNAT ? 'built-in tables, about ' + pct(1 - (KR.classic + KR.low + KR.medium + KR.high) / 4) : pct(ed(k))}**${k === 'coin' ? ` (pays ${+oddsOf('coin').p.toFixed(3)}x, you win ${pct(coinWinChance())} of flips)` : k === 'dice' ? ` (pays ${+oddsOf('dice').p.toFixed(3)}x, you win about ${pct(oddsOf('dice').w)} of rolls)` : k === 'roulette' ? ` (even-money bets win ${pct(Math.min(18 / 37, (1 - ed('roulette')) / 2))})` : (k === 'crash' || k === 'crashm') ? ` (${pct((1 - ed(k)) / 2)} reach 2.00x)` : ''}`).join('\n'), flags: 64 });
  }
if (i.commandName === 'link') {
  if (!currentWebsiteLink) {
    return i.reply({ content: 'The website link is starting. Please try again shortly.', flags: 64 });
  }
  return i.reply({ content: `🎰 **Royal Bear Casino Website:** ${currentWebsiteLink}` });
}
  if (i.commandName === 'balance') {
    user(i.user.id, i.user.username);
    return i.reply({ content: `You have **${bal(i.user.id).toLocaleString()}** coins.`, flags: 64 });
  }
  if (i.commandName === 'wagered') {
    const t = i.options.getUser('user') || i.user, r = user(t.id, t.username);
    return i.reply({ content: `${t} has wagered **${r.wagered.toLocaleString()}** coins in total. Rakeback waiting: **${Math.floor(r.rake).toLocaleString()}**.`, flags: 64 });
  }
  if (i.commandName === 'rakeback') {
    user(i.user.id, i.user.username);
    try { const r = G['rake.claim'](i.user.id); return i.reply({ content: `Claimed **${r.amt.toLocaleString()}** coins of rakeback. Balance: **${bal(i.user.id).toLocaleString()}**.`, flags: 64 }); }
    catch (e) { return i.reply({ content: typeof e === 'string' ? e : 'Something went wrong.', flags: 64 }); }
  }
  if (i.commandName === 'removewagered') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can do that.', flags: 64 });
    const t = i.options.getUser('user'), n = i.options.getInteger('amount'); user(t.id, t.username);
    const take = Math.min(n, q.get.get(t.id).wagered);
    if (take < 1) return i.reply({ content: `${t} has no wagered amount to remove.`, flags: 64 });
    db.prepare('update users set wagered=wagered-?, rake=max(0, rake-?) where id=?').run(take, take * RAKEBACK, t.id);
    q.log.run(Date.now(), t.id, -take, 'wager_adjust', i.user.id); // keeps /stats in step with the new total
    const u2 = q.get.get(t.id);
    return i.reply({ content: `Removed **${take.toLocaleString()}** from ${t}'s wagered total. New wagered: **${u2.wagered.toLocaleString()}**. Pending rakeback is now **${Math.floor(u2.rake).toLocaleString()}**.`, flags: 64 });
  }
  if (i.commandName === 'stats') {
    const t = i.options.getUser('user') || i.user;
    if (t.id !== i.user.id && !i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only administrators can view other players’ stats.', flags: 64 });
    user(t.id, t.username);
    const r = playerStats(t.id), net = r.won - r.wagered, me = q.get.get(t.id), f = n => Number(n).toLocaleString();
    const h = db.prepare('select count(*) n, coalesce(sum(pay<bet),0) lost, coalesce(sum(pay>bet),0) won, coalesce(sum(case when pay<bet then bet-pay end),0) lc from rounds where uid=?').get(t.id);
    const top = db.prepare('select game, sum(case when pay<bet then bet-pay else 0 end) lc from rounds where uid=? group by game having lc>0 order by lc desc limit 3').all(t.id);
    const e = new EmbedBuilder().setColor(net < 0 ? 0xed4245 : 0x57f287).setTitle('📊 Player Stats')
      .setAuthor({ name: t.username, iconURL: t.displayAvatarURL() }).setThumbnail(t.displayAvatarURL())
      .setDescription(net < 0 ? `**${t.username}** is down **${f(-net)}** coins overall.` : `**${t.username}** is up **${f(net)}** coins overall.`)
      .addFields(
        { name: '💰 Wagered', value: `**${f(r.wagered)}**`, inline: true },
        { name: '🏆 Won back', value: `**${f(r.won)}**`, inline: true },
        { name: net < 0 ? '📉 Net loss' : '📈 Net profit', value: `**${f(Math.abs(net))}**`, inline: true },
        { name: '🔴 Games lost', value: `**${f(h.lost)}**${h.n ? ` (${Math.round(h.lost * 100 / h.n)}%)` : ''}`, inline: true },
        { name: '🟢 Games won', value: `**${f(h.won)}**`, inline: true },
        { name: '💸 Coins lost in lost games', value: `**${f(h.lc)}**`, inline: true },
        { name: '🎮 Rounds played', value: `**${f(r.rounds)}**`, inline: true },
        { name: '🎁 Rakeback claimed', value: `**${f(r.rake)}**`, inline: true },
        { name: '👛 Balance', value: `**${f(me.bal)}**`, inline: true },
        { name: '😬 Most coins lost on', value: top.length ? top.map((x, n) => `${['🥇', '🥈', '🥉'][n]} ${TITLES[x.game] || x.game}: **${f(x.lc)}**`).join('\n') : 'Nothing yet' },
      )
      .setImage('attachment://stats-banner.png').setFooter({ text: 'Casino Stats · games lost/won count rounds since history tracking began' }).setTimestamp();
    return i.reply({ embeds: [e], files: [new AttachmentBuilder(path.join(__dirname, 'public', 'img', 'stats-banner.png'), { name: 'stats-banner.png' })], flags: 64 });
  }
  if (i.commandName === 'leaderboard') {
    const rows = db.prepare('select name,wagered from users where wagered>0 order by wagered desc limit 10').all();
    return i.reply({ content: rows.length ? '**Top wagered**\n' + rows.map((r, n) => `${n + 1}. **${r.name}** - ${r.wagered.toLocaleString()}`).join('\n') : 'Nobody has wagered yet.' });
  }
  if (i.commandName === 'deposit') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator)) return i.reply({ content: 'Only server administrators can deposit coins.', flags: 64 });
    const t = i.options.getUser('user'), n = i.options.getInteger('amount');
    user(t.id, t.username); adj(t.id, n, 'admin', i.user.id);
    i.reply({ content: `Added **${n.toLocaleString()}** coins to ${t}. New balance: **${bal(t.id).toLocaleString()}**.` });
  }
  if (i.commandName === 'withdraw') {
    if (!i.memberPermissions?.has(PermissionFlagsBits.Administrator))
      return i.reply({ content: 'Only administrators can withdraw coins.', flags: 64 });

    const t = i.options.getUser('user');
    const n = i.options.getInteger('amount');

    user(t.id, t.username);

    if (bal(t.id) < n)
      return i.reply({ content: 'That player does not have enough coins.', flags: 64 });

    adj(t.id, -n, 'admin_withdraw', i.user.id);

    return i.reply({
      content: `Removed **${n.toLocaleString()}** coins from ${t}. Remaining balance: **${bal(t.id).toLocaleString()}**.`,
      flags: 64
    });
  }
});

G['free.refill'] = u => { q.fset.run(FREE_START, real(u)); return { fbal: FREE_START }; };

/* ---------- rakeback: a slice of everything you wager, claimable any time ---------- */
G['rake.claim'] = u => {
  const amt = Math.floor(q.get.get(u).rake);
  if (amt < 1) throw 'Nothing to claim yet. You earn ' + +(RAKEBACK * 100).toFixed(2) + '% of everything you wager.';
  q.rk.run(-amt, u); adj(u, amt, 'rakeback'); return { amt };
};

/* ---------- live games feed (posts every finished round to a Discord channel) ---------- */
const LIVE = E.LIVE_CHANNEL_ID || '1578070758096113686';
const TITLES = { coin: 'Coinflip', pvp: 'Coinflip PvP', mines: 'Gem Miner', dice: 'Dice', roulette: 'Roulette', bj: 'Blackjack', slots: 'Slots', crash: 'Crash', baccarat: 'Baccarat', hilo: 'Hi-Lo', xmas: "Santa's Wheel", bloom: 'Bloom Collector', gift: 'Beesmas Gift Drop', tree: 'Beesmas Tree Climb', crashm: 'Manual Crash', keno: 'Keno', jelly: 'Royal Jelly' };
const card = c => (typeof c === 'number' ? RK[c - 1] : c.r + c.s);
const SYMS = ['Smiley', 'Dog', 'Cat', 'Blue', 'Bird'];
function details(game, b, o, m, me) {
  switch (game) {
    case 'coin': return [['Pick', b.side], ['Result', o.res]];
    case 'pvp': return [['Opponent', o.opp], ['Coin', o.res], ['Winner', o.won ? me.name : o.opp]];
    case 'dice': return [['Mode', b.mode === 'Lowest' ? 'Lowest' : 'Highest'], ['Dice', Math.min(20, Math.max(1, b.n | 0))], ['Rolls', `${o.y} vs ${o.c} (computer)`]];
    case 'roulette': return [['Bets', b.pick || 'Number ' + b.num], ['Outcome Number', `${o.n} ${o.n === 0 ? '🟢' : RED.includes(o.n) ? '🔴' : '⚫'}`]];
    case 'slots': return [['Reels', o.r.map(i => SYMS[i]).join(' | ')]];
    case 'crash': return [['Target', o.target + 'x'], ['Crash point', o.cp + 'x']];
    case 'baccarat': return [['Bet', b.pick], ['Player', o.p.map(card).join(' ') + ` (${o.a})`], ['Banker', o.bk.map(card).join(' ') + ` (${o.c})`], ['Result', o.r]];
    case 'hilo': return [['Streak', o.streak || 0], ['Result', o.lost ? 'Wrong guess' : 'Cashed out'], o.lost ? ['Last cards', `${card(o.c)} → ${card(o.n)}`] : ['Multiplier', 'x' + o.m.toFixed(2)]];
    case 'bj': { const L = { bj: 'Blackjack', win: 'Win', push: 'Push', bust: 'Bust', lose: 'Lose' };
      return [[o.hands.length > 1 ? 'Your hands (split)' : 'Your hand', o.hands.map((c, i) => c.map(card).join(' ') + ` (${val(c)}) ${L[o.res[i]]}`).join('\n')], ['Dealer', o.d.map(card).join(' ') + ` (${val(o.d)})`]]; }
    case 'crashm': return [['Cash out', o.m ? 'x' + o.m.toFixed(2) : 'Crashed (no cash out)'], ['Crash point', 'x' + o.cp.toFixed(2)]];
    case 'gift': return [['Picked gift', o.pick + 1], ['Prize', 'x' + (o.gifts[o.pick] * o.sc).toFixed(2)]];
    case 'tree': return [['Branches climbed', o.level], ['Outcome', o.coal !== undefined ? 'Hit coal' : o.level === 8 ? 'Reached the star' : 'Cashed out']];
    case 'bloom': return [['Field', b.field], ['Flowers', b.trip], ['Best flower', 'x' + Math.max(...o.flowers.map(x => x.m))]];
    case 'xmas': return [['Wedge', `${o.seg + 1} / 40`]];
    case 'mines': {
      const g = Array.from({ length: 25 }, (_, i) => (m.R.includes(i) ? '💎' : m.P.includes(i) ? (i === m.hit ? '💥' : '💣') : '⬛'));
      return [['Mine Count', m.c], ['Revealed', m.R.length], ['Outcome', m.out], ['Board', '\n' + [0, 1, 2, 3, 4].map(r => g.slice(r * 5, r * 5 + 5).join('')).join('\n')]];
    }
  }
  return [];
}
function live(game, me, b, o, m) {
  try {
    if (!LIVE || !bot.isReady() || !TITLES[game]) return;
    const k = o.k, p = o.pay, before = me.bal - p + k;
    const det = details(game, b, o, m, me).map(([n, v]) => `**${n}**: ${v}`).join('\n');
    const e = new EmbedBuilder().setTitle(`${TITLES[game]} Game`).setColor(p > k ? 0x57f287 : p === 0 ? 0xed4245 : 0xfee75c)
      .setDescription(`Player: **${me.name}**\nBet: **${k.toLocaleString()}**\nPayout: **${p.toLocaleString()}**\nMultiplier: **x${(p / k).toFixed(2)}**\n\n💰 Balance: ${before.toLocaleString()} ➡️ ${me.bal.toLocaleString()}\n\n**Game Details**\n${det}`)
      .setFooter({ text: 'Casino Live' }).setTimestamp();
    bot.channels.fetch(LIVE).then(c => c.send({ embeds: [e] })).catch(err => console.error('Live feed error:', err.message));
  } catch (err) { console.error('Live feed error:', err.message); }
}

/* ---------- website ---------- */
/* ---------- temporary Cloudflare links ---------- */
let tunnelRefreshing = false;

function createQuickTunnel() {
  return new Promise((resolve, reject) => {
    const port = E.PORT || 3000;
    const child = spawn(
      require('path').join(__dirname, 'cloudflared.exe'),
      ['tunnel', '--url', `http://localhost:${port}`],
      { cwd: __dirname, windowsHide: true }
    );

    let output = '';
    let finished = false;

    const timeout = setTimeout(() => {
      if (!finished) {
        finished = true;
        child.kill();
        reject(new Error('Cloudflare took too long to create a link.'));
      }
    }, 60000);

    const checkOutput = data => {
      output += data.toString();
      const match = output.match(/https:\/\/[a-z0-9-]+\.trycloudflare\.com/i);

      if (match && !finished) {
        finished = true;
        clearTimeout(timeout);
        resolve({ url: match[0], process: child });
      }
    };

    child.stdout.on('data', checkOutput);
    child.stderr.on('data', checkOutput);

    child.on('error', error => {
      if (!finished) {
        finished = true;
        clearTimeout(timeout);
        reject(error);
      }
    });

    child.on('exit', () => {
      if (!finished) {
        finished = true;
        clearTimeout(timeout);
        reject(new Error('Cloudflare stopped before creating a link.'));
      }
    });
  });
}

async function refreshTunnel() {
  if (tunnelRefreshing) return;
  tunnelRefreshing = true;

  try {
    const next = await createQuickTunnel();
    const old = tunnelProcess;

    tunnelProcess = next.process;
    currentWebsiteLink = next.url;

    console.log('Current website link: ' + currentWebsiteLink);

    if (old) old.kill();
  } catch (error) {
    console.error('Could not refresh Cloudflare link:', error.message);
  } finally {
    tunnelRefreshing = false;
  }
}
const BASE = E.BASE_URL || 'http://localhost:3000', redir = BASE + '/auth/callback';
const app = express(); app.set('trust proxy', 1);
app.use(express.json(), cookies({ name: 'casino', keys: [E.SESSION_SECRET], maxAge: 864e5, httpOnly: true, sameSite: 'lax', secure: BASE.startsWith('https') }));
app.use(express.static('public'));
const auth = (req, res, next) => (req.session.u ? next() : res.status(401).json({ error: 'login' }));

app.get('/auth/login', (req, res) => {
  const st = crypto.randomBytes(16).toString('hex'); req.session.st = st;
  res.redirect('https://discord.com/api/oauth2/authorize?' + new URLSearchParams({ client_id: E.CLIENT_ID, redirect_uri: redir, response_type: 'code', scope: 'identify guilds', state: st }));
});
app.get('/auth/callback', async (req, res) => {
  try {
    if (!req.query.code || req.query.state !== req.session.st) throw new Error('State mismatch: the browser cookie was missing. You must open the site at the same address as BASE_URL (' + BASE + ') and register ' + redir + ' in the Discord Developer Portal.');
    const t = await (await fetch('https://discord.com/api/oauth2/token', { method: 'POST', body: new URLSearchParams({ client_id: E.CLIENT_ID, client_secret: E.CLIENT_SECRET, grant_type: 'authorization_code', code: req.query.code, redirect_uri: redir }) })).json();
    if (!t.access_token) throw new Error('Discord refused the login: ' + JSON.stringify(t) + ' (check CLIENT_SECRET and that the redirect URL matches exactly)');
    const H = { headers: { Authorization: 'Bearer ' + t.access_token } };
    const me = await (await fetch('https://discord.com/api/users/@me', H)).json();
    const gs = await (await fetch('https://discord.com/api/users/@me/guilds', H)).json();
    if (!gs.some(g => g.id === GUILD)) return res.status(403).send('Join the Discord server first, then log in again.');
    user(me.id, me.username); req.session = { u: { id: me.id, name: me.username } }; res.redirect('/');
  } catch (e) { console.error('LOGIN ERROR:', e.message); res.status(400).send('Login failed. Try again.'); }
});
app.get('/auth/logout', (req, res) => { req.session = null; res.redirect('/'); });
app.get('/api/me', auth, async (req, res) => {
  const id = req.session.u.id, adm = await isAdmin(id);
  // House edges are only sent to admins. Players get the finished numbers (payout tables, odds) but not the edge settings.
  res.json({ name: req.session.u.name, bal: bal(id), wagered: q.get.get(id).wagered, rake: q.get.get(id).rake, fbal: q.get.get(id).fbal, rb: RAKEBACK, ...(adm ? { he: ed('hilo'), se: ed('tree'), edges: GE, edge: EDGE } : {}), sf: SF(), xf: XF(), xs: XMAS_START, xe: XMAS_END, now: Date.now(), bm: BMf(), admin: adm });
});
app.get('/api/admin/history', auth, async (req, res) => {
  if (!(await isAdmin(req.session.u.id))) return res.status(403).json({ error: 'Only server administrators can view history.' });
  const qy = String(req.query.user || '').trim();
  let t = null;
  if (qy) {
    t = /^\d{5,}$/.test(qy) ? q.get.get(qy) : (db.prepare('select * from users where lower(name)=lower(?)').get(qy) || db.prepare('select * from users where lower(name) like lower(?) limit 1').get('%' + qy + '%'));
    if (!t) return res.status(404).json({ error: 'No player found with that ID or name.' });
  }
  const sel = 'select r.ts,r.uid,r.game,r.bet,r.pay,u.name from rounds r left join users u on u.id=r.uid';
  // optional filters: result = loss | win | push, game = a game key such as coin or roulette
  const result = ['loss', 'win', 'push'].includes(req.query.result) ? req.query.result : '';
  const game = String(req.query.game || '').replace(/[^a-z]/g, '').slice(0, 12);
  const where = [], args = [];
  if (t) { where.push('r.uid=?'); args.push(t.id); }
  if (game) { where.push('r.game=?'); args.push(game); }
  const w1 = where.length ? ' where ' + where.join(' and ') : '';
  const rc = { loss: 'r.pay<r.bet', win: 'r.pay>r.bet', push: 'r.pay=r.bet' }[result];
  const w2 = [...where, ...(rc ? [rc] : [])], w2s = w2.length ? ' where ' + w2.join(' and ') : '';
  const sum = db.prepare(`select count(*) n, coalesce(sum(r.pay<r.bet),0) lost, coalesce(sum(r.pay>r.bet),0) won, coalesce(sum(r.pay=r.bet),0) push,
      coalesce(sum(case when r.pay<r.bet then r.bet-r.pay end),0) lostCoins, coalesce(sum(case when r.pay>r.bet then r.pay-r.bet end),0) wonCoins from rounds r${w1}`).get(...args);
  const by = db.prepare(`select r.game, count(*) n, coalesce(sum(r.pay<r.bet),0) lost, coalesce(sum(r.pay>r.bet),0) won,
      coalesce(sum(case when r.pay<r.bet then r.bet-r.pay end),0) lostCoins from rounds r${w1} group by r.game order by lostCoins desc`).all(...args);
  const rows = db.prepare(sel + w2s + ' order by r.ts desc limit 100').all(...args);
  res.json({ player: t && { id: t.id, name: t.name, bal: t.bal, ...playerStats(t.id) }, rows, sum, by });
});
app.post('/api/admin/add', auth, async (req, res) => {
  const by = req.session.u.id;
  if (!(await isAdmin(by))) return res.status(403).json({ error: 'Only server administrators can deposit coins.' });
  const t = String(req.body.user || '').replace(/\D/g, ''), n = Math.floor(+req.body.amount);
  if (!t || !Number.isFinite(n) || n === 0 || Math.abs(n) > 1e7) return res.status(400).json({ error: 'Enter a Discord user ID and a coin amount.' });
  user(t, 'unknown'); if (bal(t) + n < 0) return res.status(400).json({ error: 'That would make their balance negative.' });
  adj(t, n, 'admin', by); res.json({ ok: 1, bal: bal(t) });
});
/* ---------- daily wheel ----------
   One free spin every 24 hours. Your Discord "cub" role decides which wheel you get (if you have several, the highest wins):
   Noob Cub < Peppermint Cub < Snow Cub < Bee Cub. Each wheel has DAILY_WEDGES equal wedges, so every wedge is 1 / DAILY_WEDGES
   (2.5%) likely. "wedges" below says how many wedges pay each amount, e.g. { 0: 14, 50: 4 } = 14 wedges pay 0 and 4 pay 50.
   Edit the numbers to retune a wheel. Each wheel must add up to exactly DAILY_WEDGES wedges, or the server refuses to start.
   Nothing can ever pay more than DAILY_HARD_MAX: it is checked at startup AND again on every single spin. */
const DAILY_HARD_MAX = 200, DAILY_COOLDOWN = 24 * 3600e3, DAILY_WEDGES = 40;
const DAILY_TIERS = [
  { key: 'noob',       name: 'Noob Cub',       role: '1558836923378966559', rank: 1, wedges: { 0: 14, 10: 10, 20: 7, 30: 4, 50: 4, 75: 1 } },                              // avg ~16 coins, best 75
  { key: 'peppermint', name: 'Peppermint Cub', role: '1558837099153858682', rank: 2, wedges: { 0: 12, 10: 9, 20: 7, 30: 4, 50: 5, 75: 2, 100: 1 } },                    // avg ~21 coins, best 100
  { key: 'snow',       name: 'Snow Cub',       role: '1558837343098507395', rank: 3, wedges: { 0: 10, 10: 8, 20: 7, 30: 5, 50: 6, 75: 2, 100: 1, 150: 1 } },                // avg ~27 coins, best 150
  { key: 'bee',        name: 'Bee Cub',        role: '1558837481091371048', rank: 4, wedges: { 0: 9, 10: 7, 20: 7, 30: 5, 50: 7, 75: 2, 100: 1, 150: 1, 200: 1 } },         // avg ~33 coins, best 200
];
for (const t of DAILY_TIERS) {
  const n = Object.values(t.wedges).reduce((a, c) => a + c, 0);
  if (n !== DAILY_WEDGES) throw new Error(`Daily wheel "${t.name}" has ${n} wedges but needs exactly ${DAILY_WEDGES}.`);
  for (const a of Object.keys(t.wedges)) if (!(Number.isInteger(+a) && +a >= 0 && +a <= DAILY_HARD_MAX)) throw new Error(`Daily wheel "${t.name}" has a ${a} coin wedge. Prizes must be whole numbers from 0 to ${DAILY_HARD_MAX}.`);
  // lay the wedges out around the wheel (big and small prizes spread apart). 7 and 40 share no factor, so every slot gets filled once.
  const flat = []; Object.keys(t.wedges).map(Number).sort((a, b) => b - a).forEach(a => { for (let i = 0; i < t.wedges[a]; i++) flat.push(a); });
  t.wheel = Array(DAILY_WEDGES); flat.forEach((a, i) => { t.wheel[(i * 7) % DAILY_WEDGES] = a; });
}
db.exec('create table if not exists daily(uid text primary key, last integer not null)');
async function cubTier(uid) { // the player's highest cub role, or null. force:true because the bot has no member-update events, so the cache can be stale
  let m;
  try { m = await (await bot.guilds.fetch(GUILD)).members.fetch({ user: uid, force: true }); }
  catch (e) { if (e && e.code === 10007) return null; console.error('Daily wheel role check failed:', e && e.message); throw 'Could not check your Discord roles right now. Try again in a moment.'; }
  let best = null;
  for (const t of DAILY_TIERS) if (m.roles.cache.has(t.role) && (!best || t.rank > best.rank)) best = t;
  return best;
}
const dailyNext = uid => { const r = db.prepare('select last from daily where uid=?').get(uid); return r ? r.last + DAILY_COOLDOWN : 0; };
const dailyIn = ms => { const m = Math.max(1, Math.ceil(ms / 60000)); return Math.floor(m / 60) + 'h ' + (m % 60) + 'm'; };
const dailyErr = (res, e) => { if (typeof e !== 'string') console.error(e); res.status(400).json({ error: typeof e === 'string' ? e : 'Server error.' }); };
const NO_CUB = 'You need a cub role to use the Daily Wheel: Noob Cub, Peppermint Cub, Snow Cub or Bee Cub.';
app.get('/api/daily', auth, async (req, res) => {
  try {
    const id = req.session.u.id, t = await cubTier(id), next = dailyNext(id), now = Date.now();
    res.json({ now, next: next > now ? next : 0, tier: t && { key: t.key, name: t.name, wheel: t.wheel }, ranks: DAILY_TIERS.map(x => x.name), error: t ? undefined : NO_CUB });
  } catch (e) { dailyErr(res, e); }
});
app.post('/api/daily/spin', auth, async (req, res) => {
  try {
    const id = req.session.u.id, t = await cubTier(id);
    if (!t) throw NO_CUB;
    // Nothing below awaits, so the cooldown check and the payout happen in one uninterrupted step: two quick clicks can never both pay.
    const now = Date.now(), next = dailyNext(id);
    if (next > now) return res.status(429).json({ error: 'You already spun today. Come back in ' + dailyIn(next - now) + '.', next, now });
    const seg = rnd(DAILY_WEDGES), amt = Math.min(DAILY_HARD_MAX, Math.max(0, Math.floor(t.wheel[seg]))); // hard cap, even if the table above were ever edited wrongly
    db.transaction(() => { db.prepare('insert into daily(uid,last) values(?,?) on conflict(uid) do update set last=excluded.last').run(id, now); if (amt > 0) adj(id, amt, 'daily'); })();
    res.json({ seg, amt, bal: bal(id), now, next: now + DAILY_COOLDOWN });
  } catch (e) { dailyErr(res, e); }
});
/* ---------- end daily wheel ---------- */

/* ---------- provably fair endpoints ---------- */
const fairPub = r => ({ hash: r.server_hash, nextHash: r.next_hash, client: r.client_seed, nonce: r.nonce });
const fairLive = uid => { const now = Date.now(); for (const [k, g] of S) if (k.length === uid.length + 1 && k.startsWith(uid) && !(k.endsWith('c') && now >= g.end)) return true; return false; };
app.get('/api/fair', auth, (req, res) => res.json(fairPub(fairActive(req.session.u.id))));
app.post('/api/fair/seed', auth, (req, res) => {
  const id = req.session.u.id, old = fairActive(id);
  // Revealing a seed while a multi-step round is open would let the player compute its later cards / tiles, so that has to finish first.
  if (fairLive(id)) return res.status(400).json({ error: 'Finish your open round first (cash out, stand or take your pick), then change your seeds.' });
  const c = req.body?.client === undefined || req.body.client === '' ? old.client_seed : String(req.body.client);
  if (!/^[\w\- ]{1,64}$/.test(c)) return res.status(400).json({ error: 'Client seed: 1 to 64 letters, numbers, spaces, - or _.' });
  db.transaction(() => { db.prepare('update fair_seeds set revealed=1 where id=?').run(old.id); fairNewRow(id, c, old.next_seed); })();
  res.json({ revealed: { seed: old.server_seed, hash: old.server_hash, client: old.client_seed, nonce: old.nonce }, ...fairPub(fairActive(id)) });
});
app.get('/api/fair/rounds', auth, (req, res) => res.json(db.prepare('select r.id,r.ts,r.game,r.action,r.bet,r.pay,r.nonce,s.revealed from fair_rounds r join fair_seeds s on s.id=r.seed_id where r.uid=? order by r.id desc limit 100').all(req.session.u.id)));
app.get('/api/fair/round/:id', auth, (req, res) => {
  const r = db.prepare('select * from fair_rounds where id=? and uid=?').get(+req.params.id || 0, req.session.u.id);
  if (!r) return res.status(404).json({ error: 'Round not found.' });
  const s = db.prepare('select * from fair_seeds where id=?').get(r.seed_id), J = x => { try { return JSON.parse(x); } catch { return {}; } };
  res.json({ id: r.id, ts: r.ts, game: r.game, action: r.action, bet: r.bet, pay: r.pay, nonce: r.nonce, draws: r.draws, req: J(r.req), params: {}, /* odds/edge stay private: saved in the db but never sent to players */ result: J(r.result), client: s.client_seed, hash: s.server_hash, seed: s.revealed ? s.server_seed : null });
});

app.post('/api/g/:game/:a', auth, (req, res) => {
  const f = G[req.params.game + '.' + req.params.a];
  if (!f) return res.status(404).json({ error: 'Unknown action.' });
  let fx = null;
  try {
    const id = req.session.u.id, b = req.body || {}, free = !!b.free && req.params.game !== 'free';
    if (free && ['pvp', 'rake'].includes(req.params.game)) throw 'Not available in free play.';
    if (!free && !['free', 'rake'].includes(req.params.game)) fx = fairBegin(id);
    const o = f(free ? 'F' + id : id, b), m = o._m; delete o._m;
    if (fx) { const fid = fairSave(fx, id, req.params.game, req.params.a, b, o); if (fid) o.fid = fid; }
    const me = q.get.get(id); o.bal = free ? me.fbal : me.bal; o.wagered = me.wagered; o.rake = me.rake; res.json(o);
    if (!free && typeof o.pay === 'number') { logRound(id, req.params.game, o.k, o.pay); live(req.params.game, me, b, o, m); } // free play is never recorded or posted
  }
  catch (e) { if (typeof e !== 'string') console.error(e); res.status(400).json({ error: typeof e === 'string' ? e : 'Server error.' }); }
  finally { if (fx) fairEnd(fx); }
});

app.listen(E.PORT || 3000, () => {
  console.log('Casino on ' + BASE);
  if (BASE.startsWith('http://localhost')) {
    refreshTunnel();
    setInterval(refreshTunnel, 10 * 60 * 1000);
  } else {
    currentWebsiteLink = BASE; // fixed address: no random Cloudflare link needed
  }
});
bot.login(E.BOT_TOKEN);
