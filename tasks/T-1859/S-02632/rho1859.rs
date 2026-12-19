// T-1859 fresh no-peer-code Rust A=1/A=2/A=6 class-walk timing and field-op engine.
// Same certified j=0 pseudo-Mersenne curves, W=64 walkers, J=64, DB=10,
// cap 8*2^10 per walker, index+1 escape on short-cycle hits lags 2..4 (history 2..16).
// A=1: plain point walk (no canonicalization; DP key includes y-half sign).
// A=2: negation fold y -> min(y,p-y), alpha/beta negated on fold.
// A=6: mu6 canonical min x among x, beta*x, beta^2*x plus y fold, unit sign*lambda^i applied to alpha/beta.
// Exact field-op counters: M=field multiplications, S=squarings, I=inversions, R=Montgomery reductions.
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

static mut CM: u64 = 0;
static mut CS: u64 = 0;
static mut CI: u64 = 0;
static mut CR: u64 = 0;

const W: usize = 64;
const DB: u32 = 10;
const CAP: u64 = 8 << DB;
const JSIZE: usize = 64;
const TSIZE: usize = 1 << 18;
const MAXADDS: u64 = 120_000_000;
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
fn mmul_raw(f: &Fld, a: u64, b: u64) -> u64 {
    let t = (a as u128) * (b as u128);
    let m = (t as u64).wrapping_mul(f.np);
    let s = t.wrapping_add((m as u128) * (f.p as u128));
    csub((s >> 64) as u64, f.p)
}
#[inline(always)]
fn fmul(f: &Fld, a: u64, b: u64) -> u64 {
    unsafe { CM += 1; CR += 1; }
    mmul_raw(f, a, b)
}
#[inline(always)]
fn fsqr(f: &Fld, a: u64) -> u64 {
    unsafe { CS += 1; CR += 1; }
    mmul_raw(f, a, a)
}
#[inline(always)]
fn mfrom(f: &Fld, a: u64) -> u64 {
    unsafe { CR += 1; }
    // Montgomery reduction of the single-limb value a
    let t = a as u128;
    let m = (t as u64).wrapping_mul(f.np);
    let s = t.wrapping_add((m as u128) * (f.p as u128));
    csub((s >> 64) as u64, f.p)
}
#[inline(always)]
fn madd(f: &Fld, a: u64, b: u64) -> u64 { csub(a + b, f.p) }
#[inline(always)]
fn msub(f: &Fld, a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    d.wrapping_add(f.p & (((a < b) as u64).wrapping_neg()))
}
#[inline(always)]
fn mneg(f: &Fld, a: u64) -> u64 { if a == 0 { 0 } else { f.p - a } }
fn mto_raw(f: &Fld, x: u64) -> u64 { mmul_raw(f, x % f.p, f.r2) }
fn minv(f: &Fld, a: u64) -> u64 {
    unsafe { CI += 1; }
    let mut e = f.p - 2;
    let mut b = a;
    let mut o = f.one;
    while e > 0 {
        if e & 1 == 1 { o = fmul(f, o, b); }
        b = fsqr(f, b);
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
        let x2 = fsqr(f, a.x);
        let num = madd(f, madd(f, madd(f, x2, x2), x2), ca);
        let den = madd(f, a.y, a.y);
        let lam = fmul(f, num, minv(f, den));
        let l2 = fsqr(f, lam);
        let x3 = msub(f, msub(f, l2, a.x), a.x);
        let y3 = msub(f, fmul(f, lam, msub(f, a.x, x3)), a.y);
        Pt { x: x3, y: y3, inf: false }
    } else {
        let dx = msub(f, b.x, a.x);
        let dy = msub(f, b.y, a.y);
        let lam = fmul(f, dy, minv(f, dx));
        let l2 = fsqr(f, lam);
        let x3 = msub(f, msub(f, l2, a.x), b.x);
        let y3 = msub(f, fmul(f, lam, msub(f, a.x, x3)), a.y);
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
struct Curve { bits: u32, ci: u32, p: u64, b: u64, r: u64, beta: u64, lam: u64, px: u64, py: u64 }
struct Rt { f: Fld, p: Pt, beta_m: u64, beta2_m: u64, lam: u64, lam2: u64 }
struct Rng { s: u64 }
impl Rng {
    fn new(s: u64) -> Self { Rng { s: if s == 0 { 0x9e3779b97f4a7c15 } else { s } } }
    #[inline(always)]
    fn next(&mut self) -> u64 { let mut x = self.s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.s = x; x }
}
fn ktrue_of(bits: u32, ci: u32, ti: u32, r: u64) -> u64 {
    let ks = 1859u64.wrapping_mul(1000003).wrapping_add(bits as u64 * 7919)
        .wrapping_add(ci as u64 * 131071).wrapping_add(ti as u64 * 101);
    1 + sm64(ks) % (r - 1)
}
struct Out { ok: u8, kout: u64, adds: u64, dps: u64, escapes: u64, restarts: u64, useless: u64, m: u64, s: u64, inv: u64, red: u64, secs: f64 }

fn init_walker(i: usize, rng: &mut Rng, r: u64, ktrue: u64, f: &Fld, ca: u64, p: Pt,
               alpha: &mut [u64; W], beta: &mut [u64; W], wp: &mut [Pt; W],
               hn: &mut [u64; W], since: &mut [u64; W]) {
    let a = 1 + rng.next() % (r - 1);
    let b = 1 + rng.next() % (r - 1);
    alpha[i] = a; beta[i] = b;
    let sc = ((a as u128 + ((b as u128) * (ktrue as u128)) % (r as u128)) % (r as u128)) as u64;
    wp[i] = if sc == 0 { Pt { x: 0, y: 0, inf: true } } else { pmul(sc, p, f, ca) };
    hn[i] = 0; since[i] = 0;
}

fn solve(mode: u8, rt: &Rt, p_curve: &Curve, r: u64, ti: u32, jumps_js: &[u64], jumps_jp: &[Pt],
         ktrue: u64, q: Pt, keys: &mut Vec<u64>, va: &mut Vec<u64>, vb: &mut Vec<u64>) -> Out {
    let f = &rt.f;
    let ca = 0u64; // j=0 curve a=0 in Montgomery form
    let p = rt.p;
    keys.fill(u64::MAX);
    let wseed = sm64(0x57414c4bu64.wrapping_add((p_curve.bits as u64) * 7919)
        .wrapping_add((p_curve.ci as u64) * 131071).wrapping_add((ti as u64) * 101));
    let mut rng = Rng::new(wseed);
    let mut alpha = [0u64; W];
    let mut beta = [0u64; W];
    let mut wp = [Pt { x: 0, y: 0, inf: true }; W];
    let mut hist = [[0u64; 16]; W];
    let mut hn = [0u64; W];
    let mut since = [0u64; W];
    // setup not counted/timed
    for i in 0..W { init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since); }
    unsafe { CM = 0; CS = 0; CI = 0; CR = 0; }
    let t0 = Instant::now();
    let mask = (1u64 << DB) - 1;
    let (mut adds, mut dps, mut escapes, mut restarts, mut useless) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut solved = false;
    let mut kout = 0u64;
    let beta_m = rt.beta_m;
    let beta2_m = rt.beta2_m;
    let lam = rt.lam;
    let lam2 = rt.lam2;
    'main: while adds < MAXADDS && !solved {
        for i in 0..W {
            if wp[i].inf {
                init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
                continue;
            }
            let xo = mfrom(f, wp[i].x);
            let yo = mfrom(f, wp[i].y);
            let yfold = yo > f.p - yo;
            let mut stkey = xo;
            if mode == 1 {
                stkey = xo | ((yfold as u64) << 63);
            } else if mode == 2 {
                if yfold {
                    wp[i].y = mneg(f, wp[i].y);
                    alpha[i] = negm(alpha[i], r);
                    beta[i] = negm(beta[i], r);
                }
            } else {
                // A=6: choose min x among x, beta*x, beta^2*x; choose lower y; unit sign*lambda^idx
                let xb_m = fmul(f, wp[i].x, beta_m);
                let xb = mfrom(f, xb_m);
                let x2_m = fmul(f, wp[i].x, beta2_m);
                let x2 = mfrom(f, x2_m);
                let (xc, idx) = if xb < xo && xb <= x2 { (xb, 1u8) } else if x2 < xo && x2 < xb { (x2, 2u8) } else { (xo, 0u8) };
                stkey = xc;
                let unit0 = if idx == 0 { 1u64 } else if idx == 1 { lam } else { lam2 };
                let unit = if yfold { negm(unit0, r) } else { unit0 };
                wp[i].x = if idx == 0 { wp[i].x } else if idx == 1 { xb_m } else { x2_m };
                if yfold { wp[i].y = mneg(f, wp[i].y); }
                alpha[i] = mulr(unit, alpha[i], r);
                beta[i] = mulr(unit, beta[i], r);
            }
            if (stkey & mask) == 0 {
                dps += 1;
                let a = alpha[i];
                let b = beta[i];
                let mut h = (sm64(stkey) as usize) & (TSIZE - 1);
                let mut probes = 0usize;
                loop {
                    let k = keys[h];
                    if k == u64::MAX {
                        keys[h] = stkey; va[h] = a; vb[h] = b;
                        break;
                    }
                    if k == stkey {
                        let a2 = va[h];
                        let b2 = vb[h];
                        if b != b2 {
                            let db = subm(b, b2, r);
                            let da = subm(a2, a, r);
                            let cand = mulr(da, powr(db, r - 2, r), r);
                            if pmul(cand, p, f, ca) == q {
                                solved = true;
                                kout = cand;
                            }
                        } else {
                            useless += 1; restarts += 1;
                            init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
                        }
                        break;
                    }
                    h = (h + 1) & (TSIZE - 1);
                    probes += 1;
                    if probes >= TSIZE { break; }
                }
                hn[i] = 0; since[i] = 0;
                if solved { break 'main; }
            }
            let hni = hn[i];
            let mut hit = 0u32;
            let mut l = 2u64;
            while l <= 16 && l <= hni {
                if hist[i][((hni - l) & 15) as usize] == stkey { hit = l as u32; break; }
                l += 1;
            }
            hist[i][(hni & 15) as usize] = stkey;
            hn[i] = hni + 1;
            let mut ix = (sm64(stkey ^ 0xA5A5A5A5A5A5A5A5) % (JSIZE as u64)) as usize;
            if hit != 0 && hit <= 4 {
                escapes += 1;
                ix = (ix + 1) % JSIZE; // index+1 class-functional escape
            }
            wp[i] = padd(f, ca, wp[i], jumps_jp[ix]);
            alpha[i] = addm(alpha[i], jumps_js[ix], r);
            adds += 1;
            since[i] += 1;
            if since[i] > CAP {
                restarts += 1;
                init_walker(i, &mut rng, r, ktrue, f, ca, p, &mut alpha, &mut beta, &mut wp, &mut hn, &mut since);
            }
        }
    }
    let elapsed = t0.elapsed().as_secs_f64();
    let ok = if solved && kout == ktrue { 1 } else { 0 };
    unsafe { Out { ok, kout, adds, dps, escapes, restarts, useless, m: CM, s: CS, inv: CI, red: CR, secs: elapsed } }
}

fn main() {
    #[cfg(windows)]
    unsafe {
        #[link(name = "kernel32")]
        extern "system" {
            fn GetCurrentThread() -> *mut core::ffi::c_void;
            fn SetThreadAffinityMask(h: *mut core::ffi::c_void, mask: usize) -> usize;
        }
        let ok = SetThreadAffinityMask(GetCurrentThread(), 1usize << 2) != 0;
        eprintln!("pin cpu2 ok={}", ok);
    }
    let args: Vec<String> = std::env::args().collect();
    let curves_path = args.get(1).map(|s| s.as_str()).unwrap_or("curves1859.tsv");
    let out_path = args.get(2).map(|s| s.as_str()).unwrap_or("rows1859.csv");
    let file = File::open(curves_path).expect("curves");
    let mut curves = Vec::new();
    for (ln, line) in BufReader::new(file).lines().enumerate() {
        let line = line.unwrap();
        if ln == 0 || line.trim().is_empty() { continue; }
        let v: Vec<&str> = line.split(',').collect();
        let g = |i: usize| -> u64 { v[i].parse().unwrap() };
        curves.push(Curve { bits: g(0) as u32, ci: g(1) as u32, p: g(2), b: g(3), r: g(4), beta: g(5), lam: g(6), px: g(7), py: g(8) });
    }
    let mut out = BufWriter::new(File::create(out_path).expect("out"));
    writeln!(out, "bits,curve,target,mode,ok,kout,adds,dps,escapes,restarts,useless,seconds,M,S,I,R").unwrap();
    let t_all = Instant::now();
    let mut keys = vec![u64::MAX; TSIZE];
    let mut va = vec![0u64; TSIZE];
    let mut vb = vec![0u64; TSIZE];
    for c in curves.iter() {
        let f = make_fld(c.p);
        let ca = 0u64;
        let p = Pt { x: mto_raw(&f, c.px), y: mto_raw(&f, c.py), inf: false };
        let beta2 = mulr(c.beta, c.beta, c.p);
        let lam2 = mulr(c.lam, c.lam, c.r);
        let rt = Rt { f, p, beta_m: mto_raw(&f, c.beta), beta2_m: mto_raw(&f, beta2), lam: c.lam, lam2 };
        let mut js = Vec::with_capacity(JSIZE);
        let mut jp = Vec::with_capacity(JSIZE);
        let jseed = sm64(1859u64.wrapping_mul(1000003).wrapping_add((c.bits as u64) * 7919)
            .wrapping_add((c.ci as u64) * 131071).wrapping_add((JSIZE as u64) * 17));
        for i in 0..JSIZE {
            let s = 1 + sm64(jseed.wrapping_mul(7919).wrapping_add((i as u64) * 101)) % (c.r - 1);
            js.push(s);
            jp.push(pmul(s, rt.p, &rt.f, ca));
        }
        for ti in 0..2u32 {
            let ktrue = ktrue_of(c.bits, c.ci, ti, c.r);
            let q = pmul(ktrue, rt.p, &rt.f, ca);
            for mode in [1u8, 2, 6] {
                let o = solve(mode, &rt, c, c.r, ti, &js, &jp, ktrue, q, &mut keys, &mut va, &mut vb);
                writeln!(out, "{},{},{},{},{},{},{},{},{},{},{},{:.6},{},{},{},{}",
                    c.bits, c.ci, ti, mode, o.ok, o.kout, o.adds, o.dps, o.escapes, o.restarts, o.useless,
                    o.secs, o.m, o.s, o.inv, o.red).unwrap();
                eprintln!("bits={} curve={} target={} mode={} ok={} adds={} secs={:.3}", c.bits, c.ci, ti, mode, o.ok, o.adds, o.secs);
            }
        }
    }
    eprintln!("done elapsed_s={:.2}", t_all.elapsed().as_secs_f64());
}
