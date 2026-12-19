// T-2064 Arm B (w09 revision): fresh self-contained stdlib Rust plain r-adding DP-rho engine.
// No peer code copied or executed. Affine short-Weierstrass arithmetic with binary-GCD inverse.
// Model: J=64 fixed increment table inc[j]=c_j*P; each walker state is aP+bQ with random start;
// w walkers advance one addition per lockstep round; DP when (x & (2^DB-1))==0 (density 2^-DB);
// shared full-point DP table; DP collision solves da*P+db*Q=0 -> k=-da/db mod r, verified kP=Q;
// a walker with > cap=4*2^DB steps since its last DP is rerandomized (cap restart).
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const J: usize = 64;
const NREP: usize = 80;
const CAPMULT: u64 = 4;
const WS: [usize; 4] = [1, 4, 16, 64];
const LEVELS: [(u64, [u64; 3]); 3] = [(24, [6, 8, 10]), (32, [10, 12, 14]), (36, [12, 14, 16])];

#[derive(Copy, Clone, PartialEq)]
struct Pt { x: u64, y: u64, inf: bool }
impl Pt { fn inf() -> Pt { Pt { x: 0, y: 0, inf: true } } }

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[derive(Copy, Clone)]
struct Rng { s: u64 }
impl Rng {
    fn new(seed: u64) -> Rng { Rng { s: seed } }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.s = self.s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

#[inline(always)]
fn mulmod(a: u64, b: u64, p: u64) -> u64 { (((a as u128) * (b as u128)) % (p as u128)) as u64 }
#[inline(always)]
fn addmod(a: u64, b: u64, p: u64) -> u64 { let s = a + b; if s >= p { s - p } else { s } }
#[inline(always)]
fn submod(a: u64, b: u64, p: u64) -> u64 { if a >= b { a - b } else { a + p - b } }

#[inline(always)]
fn inv_mod(a: u64, p: u64) -> u64 {
    let (mut u, mut v) = (a % p, p);
    let (mut x1, mut x2) = (1u64, 0u64);
    while u != 1 && v != 1 {
        while (u & 1) == 0 { u >>= 1; x1 = if (x1 & 1) == 0 { x1 >> 1 } else { (x1 + p) >> 1 }; }
        while (v & 1) == 0 { v >>= 1; x2 = if (x2 & 1) == 0 { x2 >> 1 } else { (x2 + p) >> 1 }; }
        if u >= v { u -= v; x1 = if x1 >= x2 { x1 - x2 } else { x1 + p - x2 }; }
        else { v -= u; x2 = if x2 >= x1 { x2 - x1 } else { x2 + p - x1 }; }
    }
    if u == 1 { x1 % p } else { x2 % p }
}

#[inline(always)]
fn pt_add(a: &Pt, b: &Pt, p: u64, ca: u64) -> Pt {
    if a.inf { return *b; }
    if b.inf { return *a; }
    let (x1, y1, x2, y2) = (a.x, a.y, b.x, b.y);
    let den;
    let num;
    if x1 == x2 {
        if y1 != y2 { return Pt::inf(); }
        num = (3u64.wrapping_mul(mulmod(x1, x1, p)) % p + ca) % p;
        den = addmod(y1, y1, p);
    } else {
        num = submod(y2, y1, p);
        den = submod(x2, x1, p);
    }
    if den == 0 { return Pt::inf(); }
    let lam = mulmod(num, inv_mod(den, p), p);
    let l2 = mulmod(lam, lam, p);
    let x3 = submod(submod(l2, x1, p), x2, p);
    let y3 = submod(mulmod(lam, submod(x1, x3, p), p), y1, p);
    Pt { x: x3, y: y3, inf: false }
}

fn scalar_mul(mut n: u64, pt: &Pt, p: u64, ca: u64) -> Pt {
    let mut res = Pt::inf();
    let mut add = *pt;
    while n > 0 {
        if n & 1 != 0 { res = pt_add(&res, &add, p, ca); }
        n >>= 1;
        if n > 0 { add = pt_add(&add, &add, p, ca); }
    }
    res
}

#[derive(Clone)]
struct Curve { bits: u64, id: u64, p: u64, a: u64, b: u64, r: u64, px: u64, py: u64 }

struct Ctx {
    pts: Vec<Pt>,         // inc points
    cs: Vec<u64>,         // inc coefficients
    targets: Vec<(u64, Pt)>, // (k, Q)
}

fn solve_rep(cv: &Curve, ctx: &Ctx, db: u64, w: usize, rep: u64) -> (u64, u64, u64, u64, u64, u64, u64, u64, u64) {
    // returns rounds, adds, entries, capped, useless, degen, solved, verified, kfound
    let p = cv.p; let r = cv.r; let ca = cv.a;
    let P = Pt { x: cv.px, y: cv.py, inf: false };
    let (kt, Q) = ctx.targets[rep as usize];
    let mask = (1u64 << db) - 1;
    let cap = CAPMULT << db;
    let seed = mix64(cv.bits ^ (cv.id << 8) ^ (db << 16) ^ ((w as u64) << 24) ^ (rep << 32) ^ 0x2064_0B00_0000_0000);
    let mut rng = Rng::new(seed);
    let mut wa = vec![0u64; w];
    let mut wb = vec![0u64; w];
    let mut wp = vec![Pt::inf(); w];
    let mut since = vec![0u64; w];
    for i in 0..w {
        let a = 1 + rng.below(r - 1);
        let b = 1 + rng.below(r - 1);
        let pt = pt_add(&scalar_mul(a, &P, p, ca), &scalar_mul(b, &Q, p, ca), p, ca);
        wa[i] = a; wb[i] = b; wp[i] = pt;
    }
    let mut table: std::collections::HashMap<(u64, u64), (u64, u64)> = std::collections::HashMap::with_capacity(1024);
    let mut adds: u64 = 0;
    let mut entries: u64 = 0;
    let mut capped: u64 = 0;
    let mut useless: u64 = 0;
    let mut degen: u64 = 0;
    let mut solved: u64 = 0;
    let mut kfound: u64 = 0;
    let max_rounds: u64 = 5000u64 * cap + 2_000_000;
    let mut rounds: u64 = 0;
    'outer: while rounds < max_rounds {
        rounds += 1;
        for i in 0..w {
            let st = wp[i];
            let idx = (mix64(st.x) & (J as u64 - 1)) as usize;
            let mut np = pt_add(&st, &ctx.pts[idx], p, ca);
            wa[i] = { let s = wa[i] + ctx.cs[idx]; if s >= r { s - r } else { s } };
            adds += 1;
            since[i] += 1;
            if np.inf {
                // restart walker
                let a = 1 + rng.below(r - 1); let b = 1 + rng.below(r - 1);
                np = pt_add(&scalar_mul(a, &P, p, ca), &scalar_mul(b, &Q, p, ca), p, ca);
                wa[i] = a; wb[i] = b; since[i] = 0; useless += 1;
                wp[i] = np; continue;
            }
            if since[i] > cap {
                capped += 1;
                let a = 1 + rng.below(r - 1); let b = 1 + rng.below(r - 1);
                np = pt_add(&scalar_mul(a, &P, p, ca), &scalar_mul(b, &Q, p, ca), p, ca);
                wa[i] = a; wb[i] = b; since[i] = 0;
                wp[i] = np; continue;
            }
            if (np.x & mask) == 0 {
                since[i] = 0;
                entries += 1;
                let key = (np.x, np.y);
                if let Some(&(a1, b1)) = table.get(&key) {
                    let da = if wa[i] >= a1 { wa[i] - a1 } else { wa[i] + r - a1 };
                    let db_ = if wb[i] >= b1 { wb[i] - b1 } else { wb[i] + r - b1 };
                    if db_ == 0 {
                        degen += 1;
                    } else {
                        let k = mulmod((r - da) % r, inv_mod(db_, r), r);
                        if k != 0 && scalar_mul(k, &P, p, ca) == Q {
                            solved = 1; kfound = k;
                            wp[i] = np;
                            break 'outer;
                        } else {
                            useless += 1;
                        }
                    }
                    // restart walker after hit
                    let a = 1 + rng.below(r - 1); let b = 1 + rng.below(r - 1);
                    np = pt_add(&scalar_mul(a, &P, p, ca), &scalar_mul(b, &Q, p, ca), p, ca);
                    wa[i] = a; wb[i] = b; since[i] = 0;
                } else {
                    table.insert(key, (wa[i], wb[i]));
                }
            }
            wp[i] = np;
        }
    }
    let verified = if solved == 1 && scalar_mul(kfound, &P, p, ca) == Q { 1 } else { 0 };
    (rounds, adds, entries, capped, useless, degen, solved, verified, kfound)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let infile = args.get(1).map(String::as_str).unwrap_or("curves_armB.tsv");
    let outfile = args.get(2).map(String::as_str).unwrap_or("rows_armB.tsv");
    let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
    let mut curves: Vec<Curve> = Vec::new();
    for (n, line) in BufReader::new(File::open(infile).expect("curves")).lines().enumerate() {
        let line = line.unwrap();
        if n == 0 || line.trim().is_empty() { continue; }
        let f: Vec<&str> = line.split('\t').collect();
        curves.push(Curve { bits: f[0].parse().unwrap(), id: f[1].parse().unwrap(), p: f[2].parse().unwrap(),
            a: f[3].parse().unwrap(), b: f[4].parse().unwrap(), r: f[5].parse().unwrap(),
            px: f[6].parse().unwrap(), py: f[7].parse().unwrap() });
    }
    assert_eq!(curves.len(), 15);
    // tasks: (bits_idx, curve id 0..4, db, w)
    let mut tasks: Vec<(u64, usize, u64, usize)> = Vec::new();
    for &(bits, dbs) in LEVELS.iter() {
        for ci in 0..5usize {
            for &db in dbs.iter() {
                for &w in WS.iter() { tasks.push((bits, ci, db, w)); }
            }
        }
    }
    let ntask = tasks.len();
    let slots: Vec<Mutex<Option<String>>> = (0..ntask).map(|_| Mutex::new(None)).collect();
    let cursor = AtomicUsize::new(0);
    let t0 = std::time::Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let curves = &curves; let tasks = &tasks; let slots = &slots; let cursor = &cursor;
            scope.spawn(move || loop {
                let ti = cursor.fetch_add(1, Ordering::Relaxed);
                if ti >= ntask { break; }
                let (bits, ci, db, w) = tasks[ti];
                let cv = curves.iter().find(|c| c.bits == bits && c.id == ci as u64).expect("curve").clone();
                // inc table = c_j * P
                let mut pts = Vec::with_capacity(J);
                let mut cs = Vec::with_capacity(J);
                for j in 0..J {
                    let c = 1 + (mix64(cv.bits ^ (cv.id << 12) ^ (j as u64) ^ 0xABCD_2064_0000) % (cv.r - 1));
                    let pt = scalar_mul(c, &Pt { x: cv.px, y: cv.py, inf: false }, cv.p, cv.a);
                    cs.push(c); pts.push(pt);
                }
                // 80 deterministic targets per curve
                let mut targets = Vec::with_capacity(NREP);
                for rep in 0..NREP {
                    let kt = 1 + (mix64(cv.bits ^ (cv.id << 16) ^ ((rep as u64) << 8) ^ 0x7A66_2064_0001) % (cv.r - 1));
                    let q = scalar_mul(kt, &Pt { x: cv.px, y: cv.py, inf: false }, cv.p, cv.a);
                    targets.push((kt, q));
                }
                let ctx = Ctx { pts, cs, targets };
                let mut s = String::new();
                for rep in 0..NREP {
                    let (rounds, adds, entries, capped, useless, degen, solved, verified, kfound) =
                        solve_rep(&cv, &ctx, db, w, rep as u64);
                    let kt = ctx.targets[rep].0;
                    s.push_str(&format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                        bits, ci, db, w, rep, rounds, adds, entries, capped, useless, degen, solved, verified, kfound, kt));
                }
                *slots[ti].lock().unwrap() = Some(s);
            });
        }
    });
    let mut f = std::io::BufWriter::new(File::create(outfile).expect("out"));
    write!(f, "bits\tcurve\tdb\tw\trep\trounds\tadds\tentries\tcapped\tuseless\tdegen\tsolved\tverified\tkfound\ttarget\n").unwrap();
    let mut ns = 0u64; let mut nv = 0u64;
    for slot in slots { let s = slot.into_inner().unwrap().unwrap(); for ln in s.lines() {
        let g: Vec<&str> = ln.split('\t').collect(); ns += g[11].parse::<u64>().unwrap(); nv += g[12].parse::<u64>().unwrap();
        writeln!(f, "{}", ln).unwrap();
    } }
    eprintln!("armB done tasks={} rows={} solved={} verified={} threads={} elapsed_s={:.2}",
        ntask, ntask * NREP, ns, nv, threads, t0.elapsed().as_secs_f64());
}
