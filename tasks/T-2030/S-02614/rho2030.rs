// T-2030 fresh no-peer-code Rust A=2 negated folded rho engine.
// Fixed protocol: W=64 walkers, DB=10, J in {64,256}, cap u=8 multiples of
// 2^DB per walker since last DP/restart, index+1 and random class-functional
// escapes on short-cycle hits at lags 2..4 (history scan lags 2..16).
// Curves are CM D=-11 j=-32768, 10 fresh certified curves per bit size
// 32/36/40/44; targets per curve 16, so 160 targets per (size,J,escape) cell.
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const W: usize = 64;
const DB: u32 = 10;
const CAP: u64 = 8 << DB;
const TSIZE: usize = 1 << 15;
const MAXADDS: u64 = 400_000_000;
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
fn csub(r: u64, p: u64) -> u64 {
    let m = ((r >= p) as u64).wrapping_neg();
    r - (p & m)
}
#[inline(always)]
fn addm(a: u64, b: u64, p: u64) -> u64 { csub(a + b, p) }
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
    let mut out = 1u64;
    while e > 0 {
        if e & 1 == 1 { out = mulr(out, a, r); }
        a = mulr(a, a, r);
        e >>= 1;
    }
    out
}

#[derive(Clone, Copy)]
struct Fld {
    p: u64,
    np: u64,
    r2: u64,
    one: u64,
}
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
fn mmul(f: &Fld, a: u64, b: u64) -> u64 {
    let t = (a as u128) * (b as u128);
    let m = (t as u64).wrapping_mul(f.np);
    let s = t.wrapping_add((m as u128) * (f.p as u128));
    csub((s >> 64) as u64, f.p)
}
#[inline(always)]
fn madd(f: &Fld, a: u64, b: u64) -> u64 { csub(a.wrapping_add(b), f.p) }
#[inline(always)]
fn msub(f: &Fld, a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    d.wrapping_add(f.p & (((a < b) as u64).wrapping_neg()))
}
#[inline(always)]
fn mneg(f: &Fld, a: u64) -> u64 { if a == 0 { 0 } else { f.p - a } }
#[inline(always)]
fn mto(f: &Fld, x: u64) -> u64 { mmul(f, x % f.p, f.r2) }
#[inline(always)]
fn mfrom(f: &Fld, x: u64) -> u64 { mmul(f, x, 1) }
fn minv(f: &Fld, a: u64) -> u64 {
    let mut e = f.p - 2;
    let mut base = a;
    let mut out = f.one;
    while e > 0 {
        if e & 1 == 1 { out = mmul(f, out, base); }
        base = mmul(f, base, base);
        e >>= 1;
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Pt { x: u64, y: u64, inf: bool }

#[inline(always)]
fn padd(f: &Fld, ca: u64, a: Pt, b: Pt) -> Pt {
    if a.inf { return b; }
    if b.inf { return a; }
    if a.x == b.x {
        if madd(f, a.y, b.y) == 0 {
            return Pt { x: 0, y: 0, inf: true };
        }
        // doubling
        let x2 = mmul(f, a.x, a.x);
        let x2_2 = madd(f, x2, x2);
        let num = madd(f, madd(f, x2_2, x2), ca);
        let den = madd(f, a.y, a.y);
        let lam = mmul(f, num, minv(f, den));
        let l2 = mmul(f, lam, lam);
        let x3 = msub(f, msub(f, l2, a.x), a.x);
        let y3 = msub(f, mmul(f, lam, msub(f, a.x, x3)), a.y);
        Pt { x: x3, y: y3, inf: false }
    } else {
        let dx = msub(f, b.x, a.x);
        let dy = msub(f, b.y, a.y);
        let lam = mmul(f, dy, minv(f, dx));
        let l2 = mmul(f, lam, lam);
        let x3 = msub(f, msub(f, l2, a.x), b.x);
        let y3 = msub(f, mmul(f, lam, msub(f, a.x, x3)), a.y);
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

#[derive(Clone)]
struct Curve {
    bits: u32,
    ci: u32,
    p: u64,
    a: u64,
    b: u64,
    r: u64,
    t: i64,
    v: u64,
    px: u64,
    py: u64,
}
struct Rt {
    f: Fld,
    ca: u64,
    p: Pt,
}
struct Jumps {
    js: Vec<u64>,
    jp: Vec<Pt>,
}

struct Rng { s: u64 }
impl Rng {
    fn new(seed: u64) -> Self { Rng { s: if seed == 0 { 0x9e3779b97f4a7c15 } else { seed } } }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let mut x = self.s;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.s = x;
        x
    }
}

struct RowOut {
    kout: u64,
    adds: u64,
    dps: u64,
    escapes: u64,
    restarts: u64,
    useless: u64,
    degen: u64,
    ok: u8,
}

fn ktrue_of(bits: u32, ci: u32, ti: u32, r: u64) -> u64 {
    let kseed = 2030u64.wrapping_mul(1000003)
        .wrapping_add(bits as u64 * 7919)
        .wrapping_add(ci as u64 * 131071)
        .wrapping_add(ti as u64 * 101);
    1 + sm64(kseed) % (r - 1)
}

fn init_walker(i: usize, rng: &mut Rng, r: u64, ktrue: u64, f: &Fld, ca: u64, p: Pt,
               alpha: &mut [u64; W], beta: &mut [u64; W], wp: &mut [Pt; W],
               hn: &mut [u64; W], since: &mut [u64; W]) {
    let a = 1 + rng.next() % (r - 1);
    let b = 1 + rng.next() % (r - 1);
    alpha[i] = a;
    beta[i] = b;
    let sc = ((a as u128 + ((b as u128) * (ktrue as u128)) % (r as u128)) % (r as u128)) as u64;
    wp[i] = if sc == 0 { Pt { x: 0, y: 0, inf: true } } else { pmul(sc, p, f, ca) };
    hn[i] = 0;
    since[i] = 0;
}

// The real run function needs r; keep it separate to avoid refactoring Rt.
fn run_target(bits: u32, ci: u32, ti: u32, j: usize, emode: u8, r: u64,
              rt: &Rt, jumps: &Jumps, ktrue: u64, q: Pt,
              keys: &mut Vec<u64>, va: &mut Vec<u64>, vb: &mut Vec<u64>) -> RowOut {
    let f = &rt.f;
    let ca = rt.ca;
    let p = rt.p;
    keys.fill(u64::MAX);
    let wseed = sm64(0x57414c4bu64
        .wrapping_add((bits as u64) * 7919)
        .wrapping_add((ci as u64) * 131071)
        .wrapping_add((j as u64) * 17)
        .wrapping_add((ti as u64) * 101));
    let mut rng = Rng::new(wseed);
    let mut alpha = [0u64; W];
    let mut beta = [0u64; W];
    let mut wp = [Pt { x: 0, y: 0, inf: true }; W];
    let mut hist = [[0u64; 16]; W];
    let mut hn = [0u64; W];
    let mut since = [0u64; W];
    for i in 0..W {
        init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
    }
    let mask = (1u64 << DB) - 1;
    let mut adds = 0u64;
    let mut dps = 0u64;
    let mut escapes = 0u64;
    let mut restarts = 0u64;
    let mut useless = 0u64;
    let mut degen = 0u64;
    let mut entries = 0u64;
    let mut solved = false;
    let mut kout = 0u64;
    let mut ok = 0u8;
    'main: while adds < MAXADDS && !solved {
        for i in 0..W {
            if wp[i].inf {
                degen += 1;
                init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
                continue;
            }
            // Negation fold before stepping: canonical y = min(y, p-y), x unchanged.
            let yo = mfrom(f, wp[i].y);
            let xo = mfrom(f, wp[i].x);
            if yo > f.p - yo {
                wp[i].y = mneg(f, wp[i].y);
                alpha[i] = negm(alpha[i], r);
                beta[i] = negm(beta[i], r);
            }
            // Distinguished point check on canonical x.
            if (xo & mask) == 0 {
                dps += 1;
                let a = alpha[i];
                let b = beta[i];
                let mut h = (sm64(xo) as usize) & (TSIZE - 1);
                loop {
                    let k = keys[h];
                    if k == u64::MAX {
                        keys[h] = xo;
                        va[h] = a;
                        vb[h] = b;
                        entries += 1;
                        break;
                    }
                    if k == xo {
                        let a2 = va[h];
                        let b2 = vb[h];
                        if b != b2 {
                            let db = subm(b, b2, r);
                            let da = subm(a2, a, r);
                            let cand = mulr(da, powr(db, r - 2, r), r);
                            if pmul(cand, p, f, ca) == q {
                                solved = true;
                                kout = cand;
                                ok = if cand == ktrue { 1 } else { 0 };
                            }
                        } else {
                            // same (alpha,beta) or same beta: self-loop, restart fresh.
                            useless += 1;
                            restarts += 1;
                            init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
                        }
                        break;
                    }
                    h = (h + 1) & (TSIZE - 1);
                }
                hn[i] = 0;
                since[i] = 0;
                if solved { break 'main; }
            }
            // Short-cycle detection over lags 2..16; escape only for lag <= 4.
            let hni = hn[i];
            let mut hit = 0u32;
            let mut l = 2u64;
            while l <= 16 && l <= hni {
                if hist[i][((hni - l) & 15) as usize] == xo {
                    hit = l as u32;
                    break;
                }
                l += 1;
            }
            hist[i][(hni & 15) as usize] = xo;
            hn[i] = hni + 1;
            let mut ix = (sm64(xo ^ 0xA5A5A5A5A5A5A5A5) % (j as u64)) as usize;
            if hit != 0 && hit <= 4 {
                escapes += 1;
                let shift = if emode == 0 {
                    1usize
                } else {
                    1 + (rng.next() % ((j - 1) as u64)) as usize
                };
                ix = (ix + shift) % j;
            }
            wp[i] = padd(f, ca, wp[i], jumps.jp[ix]);
            alpha[i] = addm(alpha[i], jumps.js[ix], r);
            adds += 1;
            since[i] += 1;
            if since[i] > CAP {
                restarts += 1;
                init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
            }
        }
    }
    if !solved { kout = 0; ok = 0; }
    RowOut { kout, adds, dps, escapes, restarts, useless, degen, ok }
}

fn load_curves(path: &str) -> Vec<Curve> {
    let file = File::open(path).expect("curves");
    let mut out = Vec::new();
    for (ln, line) in BufReader::new(file).lines().enumerate() {
        let line = line.unwrap();
        if ln == 0 || line.trim().is_empty() { continue; }
        let s: Vec<&str> = line.split(',').collect();
        let g = |i: usize| -> u64 { s[i].parse().unwrap() };
        out.push(Curve {
            bits: g(0) as u32, ci: g(1) as u32, p: g(2), a: g(3), b: g(4), r: g(5),
            t: s[6].parse::<i64>().unwrap(), v: g(7), px: g(8), py: g(9),
        });
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let curves_path = args.get(1).map(|s| s.as_str()).unwrap_or("curves2030.tsv");
    let out_path = args.get(2).map(|s| s.as_str()).unwrap_or("rows2030.csv");
    let nthreads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);
    let limit: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(usize::MAX);
    let curves = Arc::new(load_curves(curves_path));
    // Prepare curve runtimes and jumps per curve/J.
    let mut rts = Vec::new();
    let mut j64 = Vec::new();
    let mut j256 = Vec::new();
    for c in curves.iter() {
        let f = make_fld(c.p);
        let ca = mto(&f, c.a);
        let p = Pt { x: mto(&f, c.px), y: mto(&f, c.py), inf: false };
        let rt = Rt { f, ca, p };
        for &jj in &[64usize, 256usize] {
            let jspeed = sm64(2030u64.wrapping_mul(1000003)
                .wrapping_add(c.bits as u64 * 7919)
                .wrapping_add(c.ci as u64 * 131071)
                .wrapping_add((jj as u64) * 17)
                ^ 0x4a554d5053);
            let mut js = Vec::with_capacity(jj);
            let mut jp = Vec::with_capacity(jj);
            for i in 0..jj {
                let s = 1 + sm64(jspeed.wrapping_mul(7919).wrapping_add((i as u64) * 101)) % (c.r - 1);
                js.push(s);
                jp.push(pmul(s, p, &rt.f, ca));
            }
            if jj == 64 { j64.push(Jumps { js, jp }); } else { j256.push(Jumps { js, jp }); }
        }
        rts.push(rt);
    }
    let rts = Arc::new(rts);
    let j64 = Arc::new(j64);
    let j256 = Arc::new(j256);
    // Jobs: bits x curve(10) x target(16) x J(2) x escape(2) = 2560
    let mut jobs = Vec::new();
    for bits in [32u32, 36, 40, 44] {
        for (cvidx, c) in curves.iter().enumerate() {
            if c.bits != bits { continue; }
            for ti in 0..16u32 {
                for (ji, jj) in [64usize, 256usize].iter().enumerate() {
                    for em in 0..2u8 {
                        jobs.push((cvidx, bits, c.ci, ti, *jj, em, c.r, c.t, c.v));
                    }
                }
            }
        }
    }
    assert_eq!(jobs.len(), 2560);
    if limit < jobs.len() { jobs.truncate(limit); }
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let outslots: Vec<Mutex<Option<String>>> = (0..jobs.len()).map(|_| Mutex::new(None)).collect();
    let t0 = std::time::Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..nthreads {
            let jobs = Arc::clone(&jobs);
            let next = Arc::clone(&next);
            let curves = Arc::clone(&curves);
            let rts = Arc::clone(&rts);
            let j64 = Arc::clone(&j64);
            let j256 = Arc::clone(&j256);
            let slots = &outslots;
            scope.spawn(move || {
                let mut keys = vec![u64::MAX; TSIZE];
                let mut va = vec![0u64; TSIZE];
                let mut vb = vec![0u64; TSIZE];
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    if idx >= jobs.len() { break; }
                    let (cvidx, bits, ci, ti, jj, em, r, t, v) = jobs[idx];
                    let c = &curves[cvidx];
                    let rt = &rts[cvidx];
                    let jumps = if jj == 64 { &j64[cvidx] } else { &j256[cvidx] };
                    let ktrue = ktrue_of(bits, ci, ti, r);
                    let q = pmul(ktrue, rt.p, &rt.f, rt.ca);
                    let out = run_target(bits, ci, ti, jj, em, r, rt, jumps, ktrue, q, &mut keys, &mut va, &mut vb);
                    let line = format!(
                        "{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                        bits, ci, ti, jj, em, out.kout, out.adds, out.dps, out.escapes,
                        out.restarts, out.useless, out.degen, out.ok, c.t
                    );
                    let _ = (t, v, c.p);
                    *slots[idx].lock().unwrap() = Some(line);
                }
            });
        }
    });
    let fout = File::create(out_path).expect("create out");
    let mut out = BufWriter::new(fout);
    writeln!(out, "bits,ci,target,J,esc,kout,adds,dps,escapes,restarts,useless,degen,ok,t").unwrap();
    for sl in outslots {
        let line = sl.into_inner().unwrap().expect("slot");
        writeln!(out, "{}", line).unwrap();
    }
    eprintln!("done jobs={} threads={} elapsed_s={:.2}", jobs.len(), nthreads, t0.elapsed().as_secs_f64());
}
