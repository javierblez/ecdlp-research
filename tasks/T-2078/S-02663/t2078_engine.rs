// T-2078 fresh Rust engine: matched-density DP-rho end-game exponent vs jump-table size J and
// trail-cap multiplier. 32-bit prime-order j=0 curves; plain r-adding walk, w lockstep walkers
// sharing one open-addressing DP table, jump table of size J, cap = capmult*2^DB non-DP steps.
// Fresh no-crate code (Montgomery 32-bit field arithmetic, affine points).
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const NCUR: usize = 5;
const NSOLVE: usize = 40;
const J_LIST: [usize; 2] = [64, 1024];
const CAP_LIST: [u64; 2] = [2, 4];
const DB_LIST: [u32; 3] = [10, 12, 14];
const W_LIST: [usize; 4] = [1, 4, 16, 64];
const TSIZE: usize = 1 << 16;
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
        let num = fp.add(fp.add(x2, x2), x2);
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

#[inline(always)]
fn add_r(a: u64, b: u64, r: u64) -> u64 { let s = a + b; if s >= r { s - r } else { s } }
#[inline(always)]
fn sub_r(a: u64, b: u64, r: u64) -> u64 { if a >= b { a - b } else { a + r - b } }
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
struct Curve { idx: usize, r: u64, p: u64, b: u64, fp: Fp, pm: Pt }

struct Row { flags: u8, adds: u32, rounds: u32, entries: u32, useless: u32, capped: u32, krec: u32 }

fn seedof(j: usize, cap: u64, db: u32, w: usize, c: usize, s: usize) -> u64 {
    mix64(0x2078u64 ^ (j as u64).wrapping_mul(0x9e3779b97f4a7c15)
        ^ (cap.wrapping_mul(0xbf58476d1ce4e5b9))
        ^ ((db as u64).wrapping_mul(0x94d049bb133111eb))
        ^ ((w as u64).wrapping_mul(0xd6e8feb86659fd93))
        ^ ((c as u64 + 1).wrapping_mul(0xa0761d6478bd642f))
        ^ ((s as u64 + 1).wrapping_mul(0xe7037ed1a0b428db)))
}

fn rerand(fp: &Fp, pp: Pt, q: Pt, r: u64, rng: &mut Rng) -> (u64, u64, Pt) {
    loop {
        let a = rng.below(r);
        let b = rng.below(r);
        let pt = p_add(fp, p_mul(fp, a, pp), p_mul(fp, b, q));
        if !pt.inf { return (a, b, pt); }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_one(cur: &Curve, jdim: usize, capmult: u64, db: u32, wdim: usize, solve_idx: usize,
           keys: &mut [u64], ta: &mut [u64], tb: &mut [u64], tgen: &mut [u32], gen: &mut u32) -> Row {
    let fp = &cur.fp;
    let r = cur.r;
    let mask: u64 = (1u64 << db) - 1;
    let cap: u64 = capmult * (1u64 << db);
    let bits: u32 = 64 - ((jdim as u64) - 1).leading_zeros();
    let sh: u32 = 64 - bits;
    let mut rng = Rng::new(seedof(jdim, capmult, db, wdim, cur.idx, solve_idx));
    let n = 1 + rng.below(r - 1);
    let q = p_mul(fp, n, cur.pm);
    if q.inf { panic!("Q inf"); }
    // jump table
    let mut jpt: Vec<Pt> = Vec::with_capacity(jdim);
    let mut jca: Vec<u64> = Vec::with_capacity(jdim);
    let mut jcb: Vec<u64> = Vec::with_capacity(jdim);
    while jpt.len() < jdim {
        let ca = 1 + rng.below(r - 1);
        let cb = 1 + rng.below(r - 1);
        let gp = p_add(fp, p_mul(fp, ca, cur.pm), p_mul(fp, cb, q));
        if !gp.inf { jca.push(ca); jcb.push(cb); jpt.push(gp); }
    }
    let mut wa = vec![0u64; wdim];
    let mut wb = vec![0u64; wdim];
    let mut wp = vec![Pt { x: 0, y: 0, inf: true }; wdim];
    let mut wx = vec![0u32; wdim];
    let mut wsince = vec![0u64; wdim];
    for i in 0..wdim {
        let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
        wa[i] = a; wb[i] = b; wp[i] = pt; wx[i] = fp.from_m(pt.x); wsince[i] = 0;
    }
    *gen = gen.wrapping_add(1);
    if *gen == 0 { for g in tgen.iter_mut() { *g = 0; } *gen = 1; }
    let cg = *gen;
    let mut adds: u64 = 0;
    let mut rounds: u64 = 0;
    let mut entries: u64 = 0;
    let mut useless: u64 = 0;
    let mut capped: u64 = 0;
    let mut solved = false;
    let mut krec: u64 = 0;
    while !solved {
        rounds += 1;
        for i in 0..wdim {
            let idx = (((wx[i] as u64).wrapping_mul(0x9e3779b97f4a7c15)) >> sh) as usize;
            let gpt = jpt[idx];
            let ca = jca[idx]; let cb = jcb[idx];
            adds += 1;
            let np = p_add(fp, wp[i], gpt);
            let na = add_r(wa[i], ca, r);
            let nb = add_r(wb[i], cb, r);
            if np.inf {
                let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
                wa[i] = a; wb[i] = b; wp[i] = pt; wx[i] = fp.from_m(pt.x); wsince[i] = 0;
                continue;
            }
            let xn = fp.from_m(np.x);
            let since = wsince[i] + 1;
            if (xn as u64 & mask) == 0 {
                let key = ((np.x as u64) << 32) | (np.y as u64);
                let mut t = (mix64(key) as usize) & TMASK;
                loop {
                    if tgen[t] != cg {
                        tgen[t] = cg; keys[t] = key; ta[t] = na; tb[t] = nb; entries += 1;
                        wa[i] = na; wb[i] = nb; wp[i] = np; wx[i] = xn; wsince[i] = 0;
                        break;
                    }
                    if keys[t] == key {
                        if tb[t] == nb {
                            useless += 1;
                            wa[i] = na; wb[i] = nb; wp[i] = np; wx[i] = xn; wsince[i] = 0;
                            break;
                        }
                        let da = sub_r(ta[t], na, r);
                        let dbb = sub_r(nb, tb[t], r);
                        let cand = mul_r(da, inv_r(dbb, r), r);
                        let qc = p_mul(fp, cand, cur.pm);
                        if !qc.inf && qc.x == q.x && qc.y == q.y {
                            solved = true; krec = cand;
                        } else {
                            let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
                            wa[i] = a; wb[i] = b; wp[i] = pt; wx[i] = fp.from_m(pt.x); wsince[i] = 0;
                        }
                        break;
                    }
                    t = (t + 1) & TMASK;
                }
                if solved { break; }
                continue;
            }
            if since >= cap {
                capped += 1;
                let (a, b, pt) = rerand(fp, cur.pm, q, r, &mut rng);
                wa[i] = a; wb[i] = b; wp[i] = pt; wx[i] = fp.from_m(pt.x); wsince[i] = 0;
                continue;
            }
            wa[i] = na; wb[i] = nb; wp[i] = np; wx[i] = xn; wsince[i] = since;
        }
    }
    let _ = rounds;
    Row { flags: if solved { 3 } else { 0 }, adds: adds as u32, rounds: rounds as u32, entries: entries as u32,
          useless: useless as u32, capped: capped as u32, krec: krec as u32 }
}

#[inline(always)]
fn pt_noop() -> Pt { Pt { x: 0, y: 0, inf: true } }

fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves_t2078.tsv".to_string());
    let out_path = args.get(2).cloned().unwrap_or_else(|| "rows.bin".to_string());
    let nthreads: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(10);
    let limit: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(usize::MAX);
    let f = File::open(&curves_path).expect("open curves");
    let mut curves: Vec<Curve> = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let t = line.trim();
        if t.is_empty() { continue; }
        let v: Vec<u64> = t.split_whitespace().map(|x| x.parse().unwrap()).collect();
        // idx p r b px py k
        let fp = Fp::new(v[1]);
        let pm = Pt { x: fp.to_m(v[4]), y: fp.to_m(v[5]), inf: false };
        curves.push(Curve { idx: v[0] as usize, r: v[2], p: v[1], b: v[3], fp, pm });
    }
    assert_eq!(curves.len(), NCUR);
    let mut tasks: Vec<(usize, usize, usize, usize, usize, usize)> = Vec::new();
    for ji in 0..J_LIST.len() { for ci in 0..CAP_LIST.len() { for di in 0..DB_LIST.len() {
        for wi in 0..W_LIST.len() { for cu in 0..NCUR { for si in 0..NSOLVE {
            tasks.push((ji, ci, di, wi, cu, si));
        } } }
    } } }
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
                let (ji, ci, di, wi, cu, si) = tasks[idx];
                let row = run_one(&curves[cu], J_LIST[ji], CAP_LIST[ci], DB_LIST[di], W_LIST[wi], si,
                                  &mut keys, &mut ta, &mut tb, &mut tgen, &mut genc);
                tx.send((idx, row)).unwrap();
            }
        }));
    }
    drop(tx);
    let mut out: Vec<Option<Row>> = (0..ntasks).map(|_| None).collect();
    let mut done = 0usize;
    for (idx, row) in rx { out[idx] = Some(row); done += 1; if done % 1200 == 0 { eprintln!("progress {}/{}", done, ntasks); } }
    for h in handles { h.join().unwrap(); }
    let mut w = std::io::BufWriter::new(File::create(&out_path).expect("create out"));
    for i in 0..ntasks {
        let r = out[i].as_ref().unwrap();
        let mut b = [0u8; 25];
        b[0] = r.flags;
        b[1..5].copy_from_slice(&r.adds.to_le_bytes());
        b[5..9].copy_from_slice(&r.rounds.to_le_bytes());
        b[9..13].copy_from_slice(&r.entries.to_le_bytes());
        b[13..17].copy_from_slice(&r.useless.to_le_bytes());
        b[17..21].copy_from_slice(&r.capped.to_le_bytes());
        b[21..25].copy_from_slice(&r.krec.to_le_bytes());
        w.write_all(&b).unwrap();
    }
    w.flush().unwrap();
    eprintln!("done rows={}", ntasks);
}
