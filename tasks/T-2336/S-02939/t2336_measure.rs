// Fresh no-peer-code measurement engine for T-2336:
// non-adaptive BSGS advice table vs adaptive DP-rho with precomputed DP table
// on certified 24/28/32-bit prime-order curves at matched (S,T) budgets.
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};

#[derive(Clone, Copy)]
struct Curve { id: &'static str, p: u64, a: u64, b: u64, px: u64, py: u64, n: u64, bits: u32 }

const CURVES: [Curve; 3] = [
    Curve { id: "I-001", p: 16417519, a: 10228913, b: 11336049, px: 652033, py: 2706993, n: 16411033, bits: 24 },
    Curve { id: "G-28", p: 189043399, a: 92832797, b: 144803748, px: 157773159, py: 110296122, n: 189025987, bits: 28 },
    Curve { id: "I-002", p: 2705429201, a: 2326774431, b: 562455903, px: 1058556315, py: 2126765909, n: 676359617, bits: 32 },
];

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
#[inline(always)]
fn inv_mod(a: u64, p: u64) -> u64 {
    // extended Euclid on u64
    let (mut t, mut newt) = (0i128, 1i128);
    let (mut r, mut newr) = (p as i128, (a % p) as i128);
    while newr != 0 {
        let q = r / newr;
        let tmp = t - q * newt; t = newt; newt = tmp;
        let tmp = r - q * newr; r = newr; newr = tmp;
    }
    if t < 0 { (t + p as i128) as u64 } else { t as u64 }
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pt { x: u64, y: u64, inf: bool }
#[inline(always)]
fn padd(P: Pt, Q: Pt, c: &Curve) -> Pt {
    if P.inf { return Q; }
    if Q.inf { return P; }
    let p = c.p;
    let lam = if P.x == Q.x {
        if (P.y + Q.y) % p == 0 { return Pt { x: 0, y: 0, inf: true }; }
        let num = (3u128 * P.x as u128 * P.x as u128 + c.a as u128) % p as u128;
        (num as u64 * inv_mod((2 * P.y) % p, p)) % p
    } else {
        let dy = (Q.y + p - P.y) % p;
        let dx = (Q.x + p - P.x) % p;
        (dy * inv_mod(dx, p)) % p
    };
    let x3 = ((lam as u128 * lam as u128 % p as u128 + 2 * p as u128 - P.x as u128 - Q.x as u128) % p as u128) as u64;
    let y3 = (lam as u128 * ((P.x + p - x3) % p) as u128 % p as u128 + p as u128 - P.y as u128) as u64 % p;
    Pt { x: x3, y: y3, inf: false }
}
#[inline(always)]
fn pneg(P: Pt, c: &Curve) -> Pt { if P.inf { P } else { Pt { x: P.x, y: (c.p - P.y) % c.p, inf: false } } }
fn pmul(mut k: u64, P: Pt, c: &Curve) -> Pt {
    let mut R = Pt { x: 0, y: 0, inf: true };
    let mut B = P;
    while k > 0 {
        if k & 1 == 1 { R = padd(R, B, c); }
        k >>= 1;
        if k > 0 { B = padd(B, B, c); }
    }
    R
}
fn on_curve(P: Pt, c: &Curve) -> bool {
    if P.inf { return true; }
    let p = c.p;
    let lhs = (P.y as u128 * P.y as u128) % p as u128;
    let rhs = (P.x as u128 * P.x as u128 % p as u128 * P.x as u128 + c.a as u128 * P.x as u128 + c.b as u128) % p as u128;
    lhs == rhs
}
fn ceil_log2(x: u64) -> u32 { 64 - (x - 1).leading_zeros() }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); mix64(self.0) }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn run_na(c: &Curve, S: u64, T: u64, n: u64, table: &HashMap<u64, u64>, K: u64) -> (bool, u64, u64) {
    let P = Pt { x: c.px, y: c.py, inf: false };
    let Q = pmul(n, P, c);
    let step = pmul(K % c.n, P, c);
    let negstep = pneg(step, c);
    let mut R = Q;
    for i in 0..T {
        if let Some(&j) = table.get(&R.x) {
            let c1 = (i * K + j) % c.n;
            let c2 = (i * K + c.n - (j % c.n)) % c.n;
            if pmul(c1, P, c) == Q { return (true, i + 1, c1); }
            if pmul(c2, P, c) == Q { return (true, i + 1, c2); }
        }
        R = padd(R, negstep, c);
    }
    (false, T, 0)
}

fn build_na_table(c: &Curve, K: u64) -> HashMap<u64, u64> {
    let P = Pt { x: c.px, y: c.py, inf: false };
    let mut t = HashMap::new();
    let mut X = Pt { x: 0, y: 0, inf: true };
    for j in 0..K {
        if !X.inf { t.entry(X.x).or_insert(j); }
        X = padd(X, P, c);
    }
    t
}

fn build_ad_table(c: &Curve, K: u64, seed: u64) -> (HashMap<u64, u64>, Vec<(u64,u64)>) {
    let P = Pt { x: c.px, y: c.py, inf: false };
    let r = c.n;
    let mut rng = Rng(seed);
    let mut jumps = Vec::with_capacity(64);
    let mut jump_pts = Vec::with_capacity(64);
    for _ in 0..64 {
        let a = 1 + rng.below(r - 1);
        let b = 1 + rng.below(r - 1);
        jumps.push((a, b));
        jump_pts.push(pmul(a, P, c));
    }
    let mask = 255u64; // 8-bit DP mask: ~1/256 steps are DPs
    let mut table: HashMap<u64, u64> = HashMap::new();
    let mut s = 1 + rng.below(r - 1);
    let mut X = pmul(s, P, c);
    let mut guard = 0u64;
    while (table.len() as u64) < K && guard < 50_000_000 {
        let j = (mix64(X.x) & 63) as usize;
        s = (s + jumps[j].0) % r;
        X = padd(X, jump_pts[j], c);
        if X.x & mask == 0 { table.entry(X.x).or_insert(s); }
        guard += 1;
    }
    (table, jumps)
}

fn run_ad(c: &Curve, T: u64, n: u64, table: &HashMap<u64, u64>, jumps: &[(u64,u64)], jump_pts_p: &[Pt], q_pts: &[Pt]) -> (bool, u64, u64) {
    let P = Pt { x: c.px, y: c.py, inf: false };
    let Q = pmul(n, P, c);
    let r = c.n;
    let mut jp = Vec::with_capacity(64);
    for j in 0..64 { jp.push(padd(jump_pts_p[j], q_pts[j], c)); }
    let mut X = Q;
    let mut A: u64 = 0;
    let mut B: u64 = 1;
    let mut visited: HashMap<u64, (u64, u64)> = HashMap::new();
    for step in 1..=T {
        let j = (mix64(X.x) & 63) as usize;
        X = padd(X, jp[j], c);
        A = (A + jumps[j].0) % r;
        B = (B + jumps[j].1) % r;
        if let Some(&s) = table.get(&X.x) {
            if B != 0 {
                let cand = ((s + r - A) % r) * inv_mod(B, r) % r;
                if pmul(cand, P, c) == Q { return (true, step, cand); }
            }
        }
        if let Some(&(A2, B2)) = visited.get(&X.x) {
            let dB = (B + r - B2) % r;
            if dB != 0 {
                let cand = ((A2 + r - A) % r) * inv_mod(dB, r) % r;
                if pmul(cand, P, c) == Q { return (true, step, cand); }
            }
        } else {
            visited.insert(X.x, (A, B));
        }
    }
    (false, T, 0)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let outpath = args.get(1).map(|s| s.as_str()).unwrap_or("rows2336.csv");
    let trials: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50);
    // budget points per curve: (S, T)
    let budgets: [Vec<(u64, u64)>; 3] = [
        vec![(4096, 1024), (4096, 4096), (16384, 4096), (65536, 4096)],
        vec![(4096, 4096), (4096, 16384), (16384, 16384), (65536, 16384)],
        vec![(4096, 8192), (4096, 32768), (16384, 32768), (65536, 32768)],
    ];
    let mut f = File::create(outpath).expect("create");
    writeln!(f, "curve,bits,p,n,S,T,attack,trial,success,queries,cand,n_planted").unwrap();
    let mut total = 0u64;
    for (ci, c) in CURVES.iter().enumerate() {
        let P = Pt { x: c.px, y: c.py, inf: false };
        assert!(on_curve(P, c));
        assert!(pmul(c.n, P, c).inf);
        let b = ceil_log2(c.p);
        let rb = ceil_log2(c.n);
        for &(S, T) in &budgets[ci] {
            let K_na = S / b as u64;
            let K_ad = S / (b as u64 + rb as u64);
            let na_table = build_na_table(c, K_na);
            let (ad_table, jumps) = build_ad_table(c, K_ad, 0x2336_0000 + ci as u64 * 100 + S);
            let jump_pts_p: Vec<Pt> = jumps.iter().map(|&(a, _)| pmul(a, P, c)).collect();
            let mut rng = Rng(0x2336_1000 + ci as u64 * 1000 + S * 7 + T);
            for attack in ["na", "ad"] {
                for trial in 0..trials {
                    let n = 1 + rng.below(c.n - 1);
                    let (succ, q, cand) = if attack == "na" {
                        run_na(c, S, T, n, &na_table, K_na)
                    } else {
                        let q_pts: Vec<Pt> = jumps.iter().map(|&(_, b)| pmul((b * n) % c.n, P, c)).collect();
                        run_ad(c, T, n, &ad_table, &jumps, &jump_pts_p, &q_pts)
                    };
                    writeln!(f, "{},{},{},{},{},{},{},{},{},{},{},{}", c.id, c.bits, c.p, c.n, S, T, attack, trial,
                             if succ { 1 } else { 0 }, q, cand, n).unwrap();
                    total += 1;
                }
            }
            eprintln!("done curve={} S={} T={} K_na={} K_ad={} total={}", c.id, S, T, K_na, K_ad, total);
        }
    }
}
