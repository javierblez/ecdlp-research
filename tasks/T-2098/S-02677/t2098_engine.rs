// T-2066 fresh Rust engine: shared-table DP-rho detection-latency sweep.
// 60 certified j=0 prime-order curves (k=24,28,32), u=s/sqrt(r) in {1/64,1/32,1/16,1/8,1/4},
// J in {1,2,4,8,16,32} round-robin walkers, W=64 fixed increments, no-DP timeout T=8,
// cap 20*T0. Fresh no-crate code; Montgomery field arithmetic (p < 2^32).
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const KS: [usize; 1] = [32];
const UT: [f64; 3] = [1.0 / 1024.0, 1.0 / 512.0, 1.0 / 256.0];
const JT: [usize; 4] = [1, 32, 128, 512];
const NCUR: usize = 20;
const NSEED: usize = 100;
const WINCS: usize = 64;
const TMO: u64 = 8;
const CAPMULT: f64 = 20.0;
const TSIZE: usize = 1 << 15;
const TMASK: usize = TSIZE - 1;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

struct Rng { s: u64 }
impl Rng {
    fn new(seed: u64) -> Rng { Rng { s: seed } }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.s = self.s.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

#[derive(Clone, Copy)]
struct Fp { p: u64, pinv: u32, r2: u32, one: u32 }
impl Fp {
    fn new(p: u64) -> Fp {
        let p32 = p as u32;
        let mut inv: u32 = 1;
        for _ in 0..5 { inv = inv.wrapping_mul(2u32.wrapping_sub(p32.wrapping_mul(inv))); }
        let pinv = inv.wrapping_neg();
        let r1 = ((1u128 << 32) % (p as u128)) as u32;
        let r2 = (((r1 as u64) * (r1 as u64)) % p) as u32;
        Fp { p, pinv, r2, one: r1 }
    }
    #[inline(always)]
    fn mul(&self, a: u32, b: u32) -> u32 {
        let t = (a as u64) * (b as u64);
        let m = ((t as u32).wrapping_mul(self.pinv)) as u64;
        let u = (((t as u128) + (m as u128) * (self.p as u128)) >> 32) as u64;
        if u >= self.p { (u - self.p) as u32 } else { u as u32 }
    }
    #[inline(always)]
    fn add(&self, a: u32, b: u32) -> u32 { let s = a as u64 + b as u64; if s >= self.p { (s - self.p) as u32 } else { s as u32 } }
    #[inline(always)]
    fn sub(&self, a: u32, b: u32) -> u32 { if a >= b { a - b } else { (a as u64 + self.p - b as u64) as u32 } }
    #[inline(always)]
    fn to_m(&self, a: u64) -> u32 { self.mul((a % self.p) as u32, self.r2) }
    #[inline(always)]
    fn from_m(&self, a: u32) -> u32 { self.mul(a, 1) }
    fn inv(&self, a: u32) -> u32 {
        let mut e = self.p - 2;
        let mut base = a;
        let mut res = self.one;
        while e > 0 {
            if e & 1 == 1 { res = self.mul(res, base); }
            base = self.mul(base, base);
            e >>= 1;
        }
        res
    }
}

#[derive(Clone, Copy)]
struct Pt { x: u32, y: u32, inf: bool }

#[inline]
fn p_add(fp: &Fp, a: Pt, b: Pt) -> Pt {
    if a.inf { return b; }
    if b.inf { return a; }
    if a.x == b.x {
        if fp.add(a.y, b.y) == 0 { return Pt { x: 0, y: 0, inf: true }; }
        let x2 = fp.mul(a.x, a.x);
        let num = fp.add(fp.add(fp.add(x2, x2), x2), 0);
        let lam = fp.mul(num, fp.inv(fp.add(a.y, a.y)));
        let x3 = fp.sub(fp.sub(fp.mul(lam, lam), a.x), a.x);
        let y3 = fp.sub(fp.mul(lam, fp.sub(a.x, x3)), a.y);
        return Pt { x: x3, y: y3, inf: false };
    }
    let lam = fp.mul(fp.sub(b.y, a.y), fp.inv(fp.sub(b.x, a.x)));
    let x3 = fp.sub(fp.sub(fp.mul(lam, lam), a.x), b.x);
    let y3 = fp.sub(fp.mul(lam, fp.sub(a.x, x3)), a.y);
    Pt { x: x3, y: y3, inf: false }
}

fn p_mul(fp: &Fp, mut k: u64, p0: Pt) -> Pt {
    let mut res = Pt { x: 0, y: 0, inf: true };
    let mut base = p0;
    while k > 0 {
        if k & 1 == 1 { res = p_add(fp, res, base); }
        base = p_add(fp, base, base);
        k >>= 1;
    }
    res
}

// scalar mod r (r < 2^33)
#[inline(always)]
fn add_r(a: u64, b: u64, r: u64) -> u64 { let s = a + b; if s >= r { s - r } else { s } }
#[inline(always)]
fn sub_r(a: u64, b: u64, r: u64) -> u64 { if a >= b { a - b } else { a + r - b } }
#[inline(always)]
fn neg_r(a: u64, r: u64) -> u64 { if a == 0 { 0 } else { r - a } }
#[inline(always)]
fn mul_r(a: u64, b: u64, r: u64) -> u64 { (((a as u128) * (b as u128)) % (r as u128)) as u64 }
fn inv_r(a: u64, r: u64) -> u64 {
    let mut e = r - 2;
    let mut base = a;
    let mut res = 1u64;
    while e > 0 {
        if e & 1 == 1 { res = mul_r(res, base, r); }
        base = mul_r(base, base, r);
        e >>= 1;
    }
    res
}

#[derive(Clone, Copy)]
struct Curve { k: usize, idx: usize, r: u64, p: u64, fp: Fp, pm: Pt }

struct Row { flags: u8, adds: u32, krec: u32 }

fn seedof(k: usize, u: usize, j: usize, c: usize, s: usize) -> u64 {
    let kidx: u64 = 0;
    let jidx: u64 = (j as u64).trailing_zeros() as u64;
    mix64(((kidx + 1) << 56) ^ ((u as u64 + 1) << 48) ^ ((jidx + 1) << 40)
        ^ ((c as u64 + 1) << 24) ^ ((s as u64 + 1) << 8) ^ 0x2098)
}

fn rerand(fp: &Fp, pp: Pt, q: Pt, r: u64, rng: &mut Rng) -> (u64, u64, Pt) {
    loop {
        let a = rng.below(r);
        let b = rng.below(r);
        let pt = p_add(fp, p_mul(fp, a, pp), p_mul(fp, b, q));
        if !pt.inf { return (a, b, pt); }
    }
}

fn run_one(cur: &Curve, u_idx: usize, jdim: usize, seed_idx: usize,
           keys: &mut [u64], ta: &mut [u64], tb: &mut [u64], tgen: &mut [u32], gen: &mut u32) -> Row {
    let fp = &cur.fp;
    let r = cur.r;
    let r64 = r;
    let sqrt_r = (r64 as f64).sqrt();
    let s_target = (UT[u_idx] * sqrt_r).max(2.0);
    let dpbits = s_target.log2().round() as u32;
    let s: u64 = 1u64 << dpbits;
    let mask: u64 = s - 1;
    let t0 = (std::f64::consts::PI * (r64 as f64) / 2.0).sqrt();
    let cap = (CAPMULT * t0 + 0.5).floor() as u64;
    let mut rng = Rng::new(seedof(cur.k, u_idx, jdim, cur.idx, seed_idx));
    let n = 1 + rng.below(r64 - 1);
    let q = p_mul(fp, n, cur.pm);
    if q.inf { panic!("Q inf"); }
    // 64 increments
    let mut incs: Vec<(u64, u64, Pt)> = Vec::with_capacity(WINCS);
    while incs.len() < WINCS {
        let ia = rng.below(r64);
        let ib = rng.below(r64);
        let ip = p_add(fp, p_mul(fp, ia, cur.pm), p_mul(fp, ib, q));
        if !ip.inf { incs.push((ia, ib, ip)); }
    }
    // walkers
    let mut wa = vec![0u64; jdim];
    let mut wb = vec![0u64; jdim];
    let mut wp = vec![Pt { x: 0, y: 0, inf: true }; jdim];
    let mut wx = vec![0u32; jdim];
    let mut wsince = vec![0u32; jdim];
    for i in 0..jdim {
        let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
        wa[i] = a; wb[i] = b; wp[i] = pt; wx[i] = fp.from_m(pt.x); wsince[i] = 0;
    }
    *gen = gen.wrapping_add(1);
    if *gen == 0 { for g in tgen.iter_mut() { *g = 0; } *gen = 1; }
    let cg = *gen;
    let limit_steps = TMO * s;
    let mut adds: u64 = 0;
    let mut wi: usize = 0;
    let mut solved: u64 = 0;
    let mut verified: u64 = 0;
    let mut restarts: u64 = 0;
    let mut krec: u32 = 0;
    while adds < cap && solved == 0 {
        adds += 1;
        let idx = ((wx[wi] as u64 * 0x9E3779B97F4A7C15u64) >> 58) as usize;
        let (ia, ib, ipt) = incs[idx];
        let np = p_add(fp, wp[wi], ipt);
        let na = add_r(wa[wi], ia, r);
        let nb = add_r(wb[wi], ib, r);
        wi += 1; if wi == jdim { wi = 0; }
        if np.inf {
            let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
            wa[(wi + jdim - 1) % jdim] = a; wb[(wi + jdim - 1) % jdim] = b; wp[(wi + jdim - 1) % jdim] = pt;
            let k = (wi + jdim - 1) % jdim; wx[k] = fp.from_m(pt.x); wsince[k] = 0; restarts += 1;
            continue;
        }
        let k = (wi + jdim - 1) % jdim;
        let xn = fp.from_m(np.x);
        let mut since = wsince[k] + 1;
        if (xn as u64 & mask) == 0 {
            since = 0;
            let key = ((np.x as u64) << 32) | (np.y as u64);
            let mut t = (mix64(key) as usize) & TMASK;
            let mut rer = false;
            loop {
                if tgen[t] != cg {
                    tgen[t] = cg; keys[t] = key; ta[t] = na; tb[t] = nb;
                    break;
                }
                if keys[t] == key {
                    let da = sub_r(na, ta[t], r);
                    let db = sub_r(nb, tb[t], r);
                    let mut good = false;
                    if db != 0 {
                        let cand = mul_r(neg_r(da, r), inv_r(db, r), r);
                        let qc = p_mul(fp, cand, cur.pm);
                        if !qc.inf && qc.x == q.x && qc.y == q.y { good = true; krec = cand as u32; }
                    }
                    if good { solved = 1; verified = 1; }
                    else {
                        let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
                        wa[k] = a; wb[k] = b; wp[k] = pt; wx[k] = fp.from_m(pt.x); wsince[k] = 0; restarts += 1;
                        rer = true;
                    }
                    break;
                }
                t = (t + 1) & TMASK;
            }
            if solved == 0 && !rer { wa[k] = na; wb[k] = nb; wp[k] = np; wx[k] = xn; wsince[k] = since; }
            continue;
        }
        if since as u64 > limit_steps {
            let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
            wa[k] = a; wb[k] = b; wp[k] = pt; wx[k] = fp.from_m(pt.x); wsince[k] = 0; restarts += 1;
            continue;
        }
        wa[k] = na; wb[k] = nb; wp[k] = np; wx[k] = xn; wsince[k] = since;
    }
    let flags: u8 = (if solved == 1 { 1 } else { 0 }) | (if verified == 1 { 2 } else { 0 }) | (if solved == 0 { 4 } else { 0 });
    Row { flags, adds: (if solved == 1 { adds } else { cap }) as u32, krec }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves_t2066.tsv".to_string());
    let out_path = args.get(2).cloned().unwrap_or_else(|| "rows.bin".to_string());
    let nthreads: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(10);
    let limit: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(usize::MAX);
    let f = File::open(&curves_path).expect("open curves");
    let mut curves: Vec<Curve> = Vec::new();
    let mut raw_lines: Vec<(usize, usize, u64, u64, u64, u64)> = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let t = line.trim();
        if t.is_empty() { continue; }
        let v: Vec<u64> = t.split_whitespace().map(|x| x.parse().unwrap()).collect();
        // k cidx p r px py b c
        raw_lines.push((v[0] as usize, v[1] as usize, v[2], v[3], v[4], v[5]));
    }
    assert_eq!(raw_lines.len(), 20);
    // order curves as k_idx (24,28,32), then curve idx 0..19 (file already ordered)
    for (k, idx, p, r, px, py) in raw_lines {
        let fp = Fp::new(p);
        let pm = Pt { x: fp.to_m(px), y: fp.to_m(py), inf: false };
        curves.push(Curve { k, idx, r, p, fp, pm });
    }
    // tasks ordered (k_idx, u_idx, J_idx, curve_idx, seed_idx)
    let mut tasks: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for ki in 0..KS.len() { for ui in 0..UT.len() { for ji in 0..JT.len() { for ci in 0..NCUR { for si in 0..NSEED {
        tasks.push((ki, ui, ji, ci, si));
    } } } } }
    if limit < tasks.len() { tasks.truncate(limit); }
    let ntasks = tasks.len();
    let tasks = Arc::new(tasks);
    let curves = Arc::new(curves);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, Row)>();
    let mut handles = Vec::new();
    for _ in 0..nthreads {
        let curves = Arc::clone(&curves);
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || {
            let mut keys = vec![0u64; TSIZE];
            let mut ta = vec![0u64; TSIZE];
            let mut tb = vec![0u64; TSIZE];
            let mut tgen = vec![0u32; TSIZE];
            let mut genc: u32 = 0;
            loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= ntasks { break; }
                let (ki, ui, ji, ci, si) = tasks[idx];
                let cur = &curves[ki * NCUR + ci];
                let row = run_one(cur, ui, JT[ji], si, &mut keys, &mut ta, &mut tb, &mut tgen, &mut genc);
                tx.send((idx, row)).unwrap();
            }
        }));
    }
    drop(tx);
    let mut out: Vec<Option<Row>> = (0..ntasks).map(|_| None).collect();
    let mut done = 0usize;
    for (idx, row) in rx { out[idx] = Some(row); done += 1; if done % 4000 == 0 { eprintln!("progress {}/{}", done, ntasks); } }
    for h in handles { h.join().unwrap(); }
    let mut w = std::io::BufWriter::new(File::create(&out_path).expect("create out"));
    for i in 0..ntasks {
        let r = out[i].as_ref().unwrap();
        let a = r.adds;
        let b = [r.flags, (a & 0xff) as u8, ((a >> 8) & 0xff) as u8, ((a >> 16) & 0xff) as u8,
                 r.krec as u8, ((r.krec >> 8) & 0xff) as u8, ((r.krec >> 16) & 0xff) as u8, ((r.krec >> 24) & 0xff) as u8];
        w.write_all(&b).unwrap();
    }
    w.flush().unwrap();
    eprintln!("done rows={}", ntasks);
}
