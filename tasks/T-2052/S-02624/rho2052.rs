// T-2052 fresh no-peer-code Rust plain full-point-key r-adding DP-rho engine.
// J=64 fixed, w in {1,4,16,64}, DB in {6,8,10,12}, capmult in {4,1};
// five certified prime-order j=0 pseudo-Mersenne curves per bit size 24/32/36.
// 400 solves per (bits,DB,w,capmult) cell, paired capmult=1 vs 4 instances.
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};

const WMAX: usize = 64;
const JSIZE: usize = 64;
const TSIZE: usize = 1 << 16;
const MAXADDS: u64 = 20_000_000;
const M1: u64 = 0x9e3779b97f4a7c15;
const M3: u64 = 0x94d049bb133111eb;
const M4: u64 = 0xbf58476d1ce4e5b9;

#[inline(always)]
fn sm64(mut x: u64) -> u64 {
    x = x.wrapping_add(M1);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}
#[inline(always)]
fn csub(r: u64, p: u64) -> u64 { let m = ((r >= p) as u64).wrapping_neg(); r - (p & m) }
#[inline(always)]
fn addm(a: u64, b: u64, p: u64) -> u64 { if a + b >= p { a + b - p } else { a + b } }
#[inline(always)]
fn subm(a: u64, b: u64, p: u64) -> u64 {
    let d = a.wrapping_sub(b);
    d.wrapping_add(p & (((a < b) as u64).wrapping_neg()))
}
#[inline(always)]
fn negm(a: u64, p: u64) -> u64 { if a == 0 { 0 } else { p - a } }
#[inline(always)]
fn mulr(a: u64, b: u64, r: u64) -> u64 { (((a as u128) * (b as u128)) % (r as u128)) as u64 }
fn powr(mut a: u64, mut e: u64, r: u64) -> u64 {
    let mut o = 1u64;
    while e > 0 { if e & 1 == 1 { o = mulr(o, a, r); } a = mulr(a, a, r); e >>= 1; }
    o
}
#[derive(Clone, Copy)]
struct Fld { p: u64, np: u64, r2: u64, one: u64 }
fn make_fld(p: u64) -> Fld {
    let mut x = p;
    for _ in 0..6 { x = x.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(x))); }
    let np = x.wrapping_neg();
    let r = ((1u128 << 64) % (p as u128)) as u64;
    let mut r2 = r;
    for _ in 0..64 { r2 = csub(r2 + r2, p); }
    Fld { p, np, r2, one: r }
}
#[inline(always)]
fn mm(f: &Fld, a: u64, b: u64) -> u64 {
    let t = (a as u128) * (b as u128);
    let m = (t as u64).wrapping_mul(f.np);
    let s = t.wrapping_add((m as u128) * (f.p as u128));
    csub((s >> 64) as u64, f.p)
}
#[inline(always)]
fn mfrom(f: &Fld, a: u64) -> u64 {
    let t = a as u128;
    let m = (t as u64).wrapping_mul(f.np);
    let s = t.wrapping_add((m as u128) * (f.p as u128));
    csub((s >> 64) as u64, f.p)
}
#[inline(always)]
fn mto(f: &Fld, x: u64) -> u64 { mm(f, x % f.p, f.r2) }
#[inline(always)]
fn madd(f: &Fld, a: u64, b: u64) -> u64 { csub(a + b, f.p) }
#[inline(always)]
fn msub(f: &Fld, a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    d.wrapping_add(f.p & (((a < b) as u64).wrapping_neg()))
}
fn minv(f: &Fld, a: u64) -> u64 {
    let mut e = f.p - 2;
    let mut b = a;
    let mut o = f.one;
    while e > 0 {
        if e & 1 == 1 { o = mm(f, o, b); }
        b = mm(f, b, b);
        e >>= 1;
    }
    o
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pt { x: u64, y: u64, inf: bool }
#[inline(always)]
fn padd(f: &Fld, ca: u64, a: Pt, b: Pt) -> Pt {
    if a.inf { return b; }
    if b.inf { return a; }
    if a.x == b.x {
        if madd(f, a.y, b.y) == 0 { return Pt { x: 0, y: 0, inf: true }; }
        let x2 = mm(f, a.x, a.x);
        let x2_2 = madd(f, x2, x2);
        let num = madd(f, madd(f, x2_2, x2), ca);
        let den = madd(f, a.y, a.y);
        let lam = mm(f, num, minv(f, den));
        let l2 = mm(f, lam, lam);
        let x3 = msub(f, msub(f, l2, a.x), a.x);
        let y3 = msub(f, mm(f, lam, msub(f, a.x, x3)), a.y);
        Pt { x: x3, y: y3, inf: false }
    } else {
        let dx = msub(f, b.x, a.x);
        let dy = msub(f, b.y, a.y);
        let lam = mm(f, dy, minv(f, dx));
        let l2 = mm(f, lam, lam);
        let x3 = msub(f, msub(f, l2, a.x), b.x);
        let y3 = msub(f, mm(f, lam, msub(f, a.x, x3)), a.y);
        Pt { x: x3, y: y3, inf: false }
    }
}
fn pmul(k: u64, p0: Pt, f: &Fld, ca: u64) -> Pt {
    let mut r = Pt { x: 0, y: 0, inf: true };
    let mut a = p0;
    let mut e = k;
    while e > 0 {
        if e & 1 == 1 { r = padd(f, ca, r, a); }
        a = padd(f, ca, a, a);
        e >>= 1;
    }
    r
}
#[derive(Clone, Copy)]
struct Curve { bits: u32, ci: u32, p: u64, b: u64, r: u64, px: u64, py: u64 }
struct Rt { f: Fld, p: Pt, r: u64 }
struct Jumps { js: Vec<u64>, jp: Vec<Pt> }
struct Rng { s: u64 }
impl Rng {
    fn new(s: u64) -> Self { Rng { s: if s == 0 { 0x9e3779b97f4a7c15 } else { s } } }
    #[inline(always)]
    fn next(&mut self) -> u64 { let mut x = self.s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.s = x; x }
}
struct Out { kout: u64, entries: u32, peak: u32, adds: u64, rounds: u64, cap_restarts: u32, useless: u32, ok: u8 }

#[inline(always)]
fn restart(i: usize, rng: &mut Rng, r: u64, kt: u64, f: &Fld, p: Pt, alpha: &mut [u64; WMAX], beta: &mut [u64; WMAX], wp: &mut [Pt; WMAX], since: &mut [u64; WMAX]) {
    let a = 1 + rng.next() % (r - 1);
    let b = 1 + rng.next() % (r - 1);
    alpha[i] = a;
    beta[i] = b;
    let sc = ((a as u128 + ((b as u128) * (kt as u128)) % (r as u128)) % (r as u128)) as u64;
    wp[i] = if sc == 0 { Pt { x: 0, y: 0, inf: true } } else { pmul(sc, p, f, 0) };
    since[i] = 0;
}

fn solve(bits: u32, ci: u32, db: u32, w: usize, capmult: u32, si: u32, rt: &Rt, jumps: &Jumps,
         keys: &mut Vec<u64>, va: &mut Vec<u64>, vb: &mut Vec<u64>) -> Out {
    let f = &rt.f;
    let r = rt.r;
    let p = rt.p;
    let m = db;
    let mask = (1u64 << db) - 1;
    let cap = (capmult as u64) << db;
    let ks = 2052u64.wrapping_mul(1000003)
        .wrapping_add((bits as u64) * 7919)
        .wrapping_add((ci as u64) * 131071)
        .wrapping_add((db as u64) * 1013)
        .wrapping_add((w as u64) * 131)
        .wrapping_add((si as u64) * 7919);
    let kt = 1 + sm64(ks) % (r - 1);
    let q = pmul(kt, p, f, 0);
    keys.fill(u64::MAX);
    // paired initial states across capmult arms (capmult not in seeds)
    let wseed = sm64(0x57414c4b534f4c56u64
        .wrapping_add((bits as u64) * 7919)
        .wrapping_add((ci as u64) * 131071)
        .wrapping_add((db as u64) * 1013)
        .wrapping_add((w as u64) * 131)
        .wrapping_add((si as u64) * 7919));
    let mut rng = Rng::new(wseed);
    let mut alpha = [0u64; WMAX];
    let mut beta = [0u64; WMAX];
    let mut wp = [Pt { x: 0, y: 0, inf: true }; WMAX];
    let mut since = [0u64; WMAX];
    for i in 0..w { restart(i, &mut rng, r, kt, f, p, &mut alpha, &mut beta, &mut wp, &mut since); }
    let mut entries: u32 = 0;
    let mut peak: u32 = 0;
    let mut adds: u64 = 0;
    let mut rounds: u64 = 0;
    let mut cap_restarts: u32 = 0;
    let mut useless: u32 = 0;
    let mut solved = false;
    let mut kout = 0u64;
    'main: while adds < MAXADDS && !solved {
        rounds += 1;
        for i in 0..w {
            if wp[i].inf {
                restart(i, &mut rng, r, kt, f, p, &mut alpha, &mut beta, &mut wp, &mut since);
                continue;
            }
            let xo = mfrom(f, wp[i].x);
            let yo = mfrom(f, wp[i].y);
            let ysign = yo > f.p - yo;
            let key = xo | ((ysign as u64) << 63);
            if (xo & mask) == 0 {
                let a = alpha[i];
                let b = beta[i];
                let mut h = (sm64(key) as usize) & (TSIZE - 1);
                let mut probes = 0usize;
                loop {
                    let k = keys[h];
                    if k == u64::MAX {
                        keys[h] = key; va[h] = a; vb[h] = b;
                        entries += 1;
                        if entries > peak { peak = entries; }
                        break;
                    }
                    if k == key {
                        let a2 = va[h];
                        let b2 = vb[h];
                        if b != b2 {
                            let db_ = subm(b, b2, r);
                            let da = subm(a2, a, r);
                            let cand = mulr(da, powr(db_, r - 2, r), r);
                            if pmul(cand, p, f, 0) == q {
                                solved = true;
                                kout = cand;
                            }
                        } else {
                            useless += 1;
                            restart(i, &mut rng, r, kt, f, p, &mut alpha, &mut beta, &mut wp, &mut since);
                        }
                        break;
                    }
                    h = (h + 1) & (TSIZE - 1);
                    probes += 1;
                    if probes >= TSIZE { break; }
                }
                if solved { break 'main; }
            }
            let ix = (sm64(key ^ 0xA5A5A5A5A5A5A5A5) % (JSIZE as u64)) as usize;
            wp[i] = padd(f, 0, wp[i], jumps.jp[ix]);
            alpha[i] = addm(alpha[i], jumps.js[ix], r);
            adds += 1;
            since[i] += 1;
            if since[i] > cap {
                cap_restarts += 1;
                restart(i, &mut rng, r, kt, f, p, &mut alpha, &mut beta, &mut wp, &mut since);
            }
        }
    }
    let ok = if solved && kout == kt { 1 } else { 0 };
    Out { kout, entries, peak, adds, rounds, cap_restarts, useless, ok }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cpath = args.get(1).map(|s| s.as_str()).unwrap_or("curves2052.tsv");
    let opath = args.get(2).map(|s| s.as_str()).unwrap_or("rows2052.csv");
    let nthreads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
    let file = File::open(cpath).expect("curves");
    let mut curves = Vec::new();
    for (ln, line) in BufReader::new(file).lines().enumerate() {
        let line = line.unwrap();
        if ln == 0 || line.trim().is_empty() { continue; }
        let s: Vec<&str> = line.split(',').collect();
        let g = |i: usize| -> u64 { s[i].parse().unwrap() };
        curves.push(Curve { bits: g(0) as u32, ci: g(1) as u32, p: g(2), b: g(3), r: g(4), px: g(7), py: g(8) });
    }
    let rts: Vec<Rt> = curves.iter().map(|c| { let f = make_fld(c.p); Rt { p: Pt { x: mto(&f, c.px), y: mto(&f, c.py), inf: false }, f, r: c.r } }).collect();
    let mut jumps_all = Vec::new();
    for (idx, c) in curves.iter().enumerate() {
        let rt = &rts[idx];
        let jseed = sm64(2052u64.wrapping_mul(1000003).wrapping_add((c.bits as u64) * 7919).wrapping_add((c.ci as u64) * 131071));
        let mut js = Vec::with_capacity(JSIZE);
        let mut jp = Vec::with_capacity(JSIZE);
        for i in 0..JSIZE {
            let s = 1 + sm64(jseed.wrapping_mul(7919).wrapping_add((i as u64) * 101)) % (c.r - 1);
            js.push(s);
            jp.push(pmul(s, rt.p, &rt.f, 0));
        }
        jumps_all.push(Jumps { js, jp });
    }
    let rts = Arc::new(rts);
    let jumps_all = Arc::new(jumps_all);
    // jobs: (cell_idx, curve_global_idx, bits, ci, db, w, capmult, solve_idx)
    let mut jobs = Vec::new();
    let mut cell_meta = Vec::new();
    for bits in [24u32, 32, 36] {
        for db in [6u32, 8, 10, 12] {
            for w in [1usize, 4, 16, 64] {
                cell_meta.push((bits, db, w, 4u32));
            }
        }
        for db in [6u32, 8] {
            for w in [1usize, 4, 16] {
                cell_meta.push((bits, db, w, 1u32));
            }
        }
    }
    for (cell_idx, &(bits, db, w, cm)) in cell_meta.iter().enumerate() {
        for si in 0..400u32 {
            let ci = si % 5u32;
            let gidx = match bits { 24 => ci, 32 => 5 + ci, _ => 10 + ci } as usize;
            jobs.push((cell_idx, gidx, bits, ci, db, w, cm, si));
        }
    }
    if let Some(lim) = args.get(4).and_then(|s| s.parse::<usize>().ok()) { if lim < jobs.len() { jobs.truncate(lim); } }
    let njobs = jobs.len();
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, String)>();
    let t0 = std::time::Instant::now();
    let mut handles = Vec::new();
    for _ in 0..nthreads {
        let jobs = Arc::clone(&jobs);
        let next = Arc::clone(&next);
        let rts = Arc::clone(&rts);
        let jumps_all = Arc::clone(&jumps_all);
        let tx = tx.clone();
        handles.push(std::thread::spawn(move || {
            let mut keys = vec![u64::MAX; TSIZE];
            let mut va = vec![0u64; TSIZE];
            let mut vb = vec![0u64; TSIZE];
            loop {
                let ji = next.fetch_add(1, Ordering::Relaxed);
                if ji >= jobs.len() { break; }
                let (cell, gidx, bits, ci, db, w, cm, si) = jobs[ji];
                let o = solve(bits, ci, db, w, cm, si, &rts[gidx], &jumps_all[gidx], &mut keys, &mut va, &mut vb);
                let line = format!("{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                    cell, bits, ci, db, w, cm, si, o.kout, o.entries, o.peak, o.adds, o.rounds, o.cap_restarts, o.useless, o.ok);
                tx.send((ji, line)).unwrap();
            }
        }));
    }
    drop(tx);
    let mut rows: Vec<Option<String>> = (0..njobs).map(|_| None).collect();
    for (ji, line) in rx { rows[ji] = Some(line); }
    for h in handles { h.join().unwrap(); }
    let mut out = BufWriter::new(File::create(opath).expect("out"));
    writeln!(out, "cell,bits,curve,DB,w,capmult,solve,kout,entries,peak,adds,rounds,cap_restarts,useless,ok").unwrap();
    for r in rows { writeln!(out, "{}", r.unwrap()).unwrap(); }
    eprintln!("done jobs={} threads={} elapsed_s={:.2}", njobs, nthreads, t0.elapsed().as_secs_f64());
}
