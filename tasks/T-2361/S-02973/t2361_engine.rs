// T-2361: 56-bit pseudo-Mersenne j=0 EC Pollard rho engine (W=32, 4-way ILP batch inv).
// Compares three trap-handling arms on identical certified instances:
//   MODE = 1: Single-hit lag 5..8 ring-buffer respawn (xr in {h4..h7}) + useless-DP respawn (T-2353 baseline).
//   MODE = 2: 3-tier Brent exact state-cycle rescue (reference).
//   MODE = 3: 2-step confirmed lag 5..8 respawn ((xr==h4 & h0==h5) | (xr==h5 & h0==h6) |
//             (xr==h6 & h0==h7) | (xr==h7 & h0==h8)), NO useless-DP respawn.
// All modes run an independent passive 3-tier Brent observer to measure uncaught traps & dead steps.
// Compiles cleanly with zero external crates: rustc -O -C target-cpu=native t2361_engine.rs -o t2361_engine

use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const W: usize = 32;
const MASK56: u64 = (1u64 << 56) - 1;

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    #[inline(always)]
    fn new(seed: u64) -> Self { Self(seed) }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn next_mod(&mut self, n: u64) -> u64 {
        let lim = u64::MAX - (u64::MAX % n);
        loop {
            let v = self.next_u64();
            if v < lim { return v % n; }
        }
    }
}

#[inline(always)]
fn part_idx(x: u64, j_mask: u64) -> usize {
    let mut z = x.wrapping_mul(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    ((z ^ (z >> 31)) & j_mask) as usize
}

#[derive(Clone, Copy)]
struct PmField {
    p: u64,
    c: u64,
}

impl PmField {
    #[inline(always)]
    fn new(p: u64) -> Self {
        let c = (1u64 << 56) - p;
        assert!(c > 0 && c < (1u64 << 16));
        Self { p, c }
    }
    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        let (d, u) = s.overflowing_sub(self.p);
        if u { s } else { d }
    }
    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 {
        let (d, u) = a.overflowing_sub(b);
        if u { d.wrapping_add(self.p) } else { d }
    }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        let prod = (a as u128) * (b as u128);
        let lo = (prod as u64) & MASK56;
        let hi = (prod >> 56) as u64;
        let t = (lo as u128) + (hi as u128) * (self.c as u128);
        let t_lo = (t as u64) & MASK56;
        let t_hi = (t >> 56) as u64;
        let r = t_lo + t_hi * self.c;
        let (d, u) = r.overflowing_sub(self.p);
        if u { r } else { d }
    }
    #[inline(always)]
    fn sqr(&self, a: u64) -> u64 { self.mul(a, a) }
    #[inline(always)]
    fn inv(&self, a: u64) -> u64 {
        let mut tbl = [0u64; 16];
        tbl[0] = 1;
        tbl[1] = a;
        let a2 = self.sqr(a);
        tbl[2] = a2;
        tbl[3] = self.mul(a2, a);
        for i in 4..16 { tbl[i] = self.mul(tbl[i - 1], a); }
        let exp = self.p - 2;
        let mut acc = tbl[((exp >> 52) & 0xF) as usize];
        let mut shift = 48i32;
        while shift >= 0 {
            acc = self.sqr(acc); acc = self.sqr(acc);
            acc = self.sqr(acc); acc = self.sqr(acc);
            acc = self.mul(acc, tbl[((exp >> shift) & 0xF) as usize]);
            shift -= 4;
        }
        acc
    }
}

#[inline(always)]
fn add_r(a: u64, b: u64, r: u64) -> u64 {
    let s = a + b;
    let (d, u) = s.overflowing_sub(r);
    if u { s } else { d }
}
#[inline(always)]
fn sub_r(a: u64, b: u64, r: u64) -> u64 {
    let (d, u) = a.overflowing_sub(b);
    if u { d.wrapping_add(r) } else { d }
}
#[inline(always)]
fn modinv_u64(a: u64, m: u64) -> u64 {
    let mut t: i128 = 0; let mut new_t: i128 = 1;
    let mut r: i128 = m as i128; let mut new_r: i128 = a as i128;
    while new_r != 0 {
        let q = r / new_r;
        let tt = t - q * new_t; t = new_t; new_t = tt;
        let tr = r - q * new_r; r = new_r; new_r = tr;
    }
    if t < 0 { (t + m as i128) as u64 } else { t as u64 }
}

#[derive(Clone, Copy)]
struct Curve {
    f: PmField,
    r: u64,
    px: u64,
    py: u64,
}

impl Curve {
    fn add_aff(&self, p1: Option<(u64, u64)>, p2: Option<(u64, u64)>) -> Option<(u64, u64)> {
        let f = self.f;
        match (p1, p2) {
            (None, q) => q,
            (p, None) => p,
            (Some((x1, y1)), Some((x2, y2))) => {
                if x1 == x2 {
                    if f.add(y1, y2) == 0 { return None; }
                    let x1_2 = f.mul(x1, x1);
                    let num = f.add(f.add(x1_2, x1_2), x1_2);
                    let den = f.add(y1, y1);
                    let lam = f.mul(num, f.inv(den));
                    let x3 = f.sub(f.sub(f.mul(lam, lam), x1), x2);
                    let y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1);
                    Some((x3, y3))
                } else {
                    let lam = f.mul(f.sub(y2, y1), f.inv(f.sub(x2, x1)));
                    let x3 = f.sub(f.sub(f.mul(lam, lam), x1), x2);
                    let y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1);
                    Some((x3, y3))
                }
            }
        }
    }
    fn mul_aff(&self, mut k: u64, mut base: Option<(u64, u64)>) -> Option<(u64, u64)> {
        let mut acc: Option<(u64, u64)> = None;
        while k > 0 {
            if (k & 1) != 0 { acc = self.add_aff(acc, base); }
            base = self.add_aff(base, base);
            k >>= 1;
        }
        acc
    }
}

#[inline(always)]
fn fold_point(f: &PmField, r: u64, y: u64, a: u64, b: u64) -> (u64, u64, u64) {
    if (y & 1) != 0 {
        let yf = if y == 0 { 0 } else { f.p - y };
        let af = if a == 0 { 0 } else { r - a };
        let bf = if b == 0 { 0 } else { r - b };
        (yf, af, bf)
    } else {
        (y, a, b)
    }
}

fn spawn_walker(c: &Curve, q: (u64, u64), rng: &mut SplitMix64) -> (u64, u64, u64, u64) {
    loop {
        let a = 1 + rng.next_mod(c.r - 1);
        let b = 1 + rng.next_mod(c.r - 1);
        let ap = c.mul_aff(a, Some((c.px, c.py)));
        let bq = c.mul_aff(b, Some(q));
        if let Some((x, y)) = c.add_aff(ap, bq) {
            let (yf, af, bf) = fold_point(&c.f, c.r, y, a, b);
            return (x, yf, af, bf);
        }
    }
}

#[inline(always)]
fn batch_inv_32(f: &PmField, dx: &[u64; W], inv_dx: &mut [u64; W]) {
    let mut p0 = [0u64; 8];
    let mut p1 = [0u64; 8];
    let mut p2 = [0u64; 8];
    let mut p3 = [0u64; 8];
    p0[0] = dx[0]; p1[0] = dx[8]; p2[0] = dx[16]; p3[0] = dx[24];
    for i in 1..8 {
        p0[i] = f.mul(p0[i - 1], dx[i]);
        p1[i] = f.mul(p1[i - 1], dx[8 + i]);
        p2[i] = f.mul(p2[i - 1], dx[16 + i]);
        p3[i] = f.mul(p3[i - 1], dx[24 + i]);
    }
    let q01 = f.mul(p0[7], p1[7]);
    let q23 = f.mul(p2[7], p3[7]);
    let tot = f.mul(q01, q23);
    let inv_tot = f.inv(tot);
    let inv_01 = f.mul(inv_tot, q23);
    let inv_23 = f.mul(inv_tot, q01);
    let mut i0 = f.mul(inv_01, p1[7]);
    let mut i1 = f.mul(inv_01, p0[7]);
    let mut i2 = f.mul(inv_23, p3[7]);
    let mut i3 = f.mul(inv_23, p2[7]);
    for i in (1..8).rev() {
        inv_dx[i]      = f.mul(i0, p0[i - 1]); i0 = f.mul(i0, dx[i]);
        inv_dx[8 + i]  = f.mul(i1, p1[i - 1]); i1 = f.mul(i1, dx[8 + i]);
        inv_dx[16 + i] = f.mul(i2, p2[i - 1]); i2 = f.mul(i2, dx[16 + i]);
        inv_dx[24 + i] = f.mul(i3, p3[i - 1]); i3 = f.mul(i3, dx[24 + i]);
    }
    inv_dx[0] = i0; inv_dx[8] = i1; inv_dx[16] = i2; inv_dx[24] = i3;
}

struct RunResult {
    adds: u64,
    dps: u64,
    entries: u64,
    useless_dps: u64,
    escapes: u64,
    cap_restarts: u64,
    lag58_respawns: u64,
    useless_dp_respawns: u64,
    brent_rescues: u64,
    degen: u64,
    k_rec: u64,
    solved: bool,
    pure_p: [u64; 8],
    chase_p: [u64; 8],
    dp_traps: u64,
    dead_adds_pure: u64,
    dead_adds_chase: u64,
    dead_walkers_end: u64,
    max_period: u64,
    trace_xor: u64,
}

#[inline(always)]
fn period_bucket(per: u64) -> usize {
    match per {
        0..=2 => 0,
        3 => 1,
        4 => 2,
        5 => 3,
        6 => 4,
        7 => 5,
        8 => 6,
        _ => 7,
    }
}

#[inline(never)]
fn run_instance<const MODE: u8>(
    c: &Curve,
    target_n: u64,
    j_size: usize,
    db: u32,
    seed: u64,
    max_adds: u64,
    trace_steps: u64,
) -> RunResult {
    assert!(j_size.is_power_of_two() && j_size >= 8 && j_size <= 1024);
    let j_mask: u64 = (j_size as u64) - 1;
    let f = c.f;
    let q = c.mul_aff(target_n, Some((c.px, c.py))).unwrap();

    let mut tab_rng = SplitMix64::new(seed ^ 0x517cc1b727220a95);
    let mut start_rng = SplitMix64::new(seed ^ 0xa5a5a5a55a5a5a5a);
    let mut esc_rng = SplitMix64::new(seed ^ 0x123456789abcdef0);

    let mut jx = vec![0u64; j_size];
    let mut jy = vec![0u64; j_size];
    let mut ja = vec![0u64; j_size];
    let mut jb = vec![0u64; j_size];
    for k in 0..j_size {
        loop {
            let a = 1 + tab_rng.next_mod(c.r - 1);
            let b = 1 + tab_rng.next_mod(c.r - 1);
            let ap = c.mul_aff(a, Some((c.px, c.py)));
            let bq = c.mul_aff(b, Some(q));
            if let Some((x, y)) = c.add_aff(ap, bq) {
                jx[k] = x; jy[k] = y; ja[k] = a; jb[k] = b;
                break;
            }
        }
    }

    let dp_mask: u64 = (1u64 << db) - 1;
    let cap_limit: u64 = 40u64 << db;

    let mut wx = [0u64; W];
    let mut wy = [0u64; W];
    let mut wa = [0u64; W];
    let mut wb = [0u64; W];
    let mut h0 = [u64::MAX; W];
    let mut h1 = [u64::MAX; W];
    let mut h2 = [u64::MAX; W];
    let mut h3 = [u64::MAX; W];
    let mut h4 = [u64::MAX; W];
    let mut h5 = [u64::MAX; W];
    let mut h6 = [u64::MAX; W];
    let mut h7 = [u64::MAX; W];
    let mut h8 = [u64::MAX; W];
    let mut pend_esc = [false; W];
    let mut since_dp = [0u64; W];

    let mut b1_pow = [1u64; W]; let mut b1_lam = [0u64; W];
    let mut b1_x = [u64::MAX; W]; let mut b1_h1 = [u64::MAX; W]; let mut b1_h2 = [u64::MAX; W]; let mut b1_h3 = [u64::MAX; W];
    let mut b1_h4 = [u64::MAX; W]; let mut b1_h5 = [u64::MAX; W]; let mut b1_h6 = [u64::MAX; W]; let mut b1_h7 = [u64::MAX; W]; let mut b1_h8 = [u64::MAX; W];
    let mut b1_pe = [false; W]; let mut b1_esc = [false; W]; let mut b1_dp = [false; W];

    let mut b2_pow = [1u64; W]; let mut b2_lam = [0u64; W];
    let mut b2_x = [u64::MAX; W]; let mut b2_h1 = [u64::MAX; W]; let mut b2_h2 = [u64::MAX; W]; let mut b2_h3 = [u64::MAX; W];
    let mut b2_h4 = [u64::MAX; W]; let mut b2_h5 = [u64::MAX; W]; let mut b2_h6 = [u64::MAX; W]; let mut b2_h7 = [u64::MAX; W]; let mut b2_h8 = [u64::MAX; W];
    let mut b2_pe = [false; W]; let mut b2_esc = [false; W]; let mut b2_dp = [false; W];

    let mut b3_pow = [1u64; W]; let mut b3_lam = [0u64; W];
    let mut b3_x = [u64::MAX; W]; let mut b3_h1 = [u64::MAX; W]; let mut b3_h2 = [u64::MAX; W]; let mut b3_h3 = [u64::MAX; W];
    let mut b3_h4 = [u64::MAX; W]; let mut b3_h5 = [u64::MAX; W]; let mut b3_h6 = [u64::MAX; W]; let mut b3_h7 = [u64::MAX; W]; let mut b3_h8 = [u64::MAX; W];
    let mut b3_pe = [false; W]; let mut b3_esc = [false; W]; let mut b3_dp = [false; W];

    let mut in_trap = [0u8; W];

    macro_rules! reset_brent {
        ($w:expr) => {{
            b1_pow[$w] = 1; b1_lam[$w] = 0; b1_x[$w] = wx[$w]; b1_h1[$w] = h1[$w]; b1_h2[$w] = h2[$w]; b1_h3[$w] = h3[$w]; b1_pe[$w] = pend_esc[$w]; b1_esc[$w] = false; b1_dp[$w] = false;
            b2_pow[$w] = 1; b2_lam[$w] = 0; b2_x[$w] = wx[$w]; b2_h1[$w] = h1[$w]; b2_h2[$w] = h2[$w]; b2_h3[$w] = h3[$w]; b2_pe[$w] = pend_esc[$w]; b2_esc[$w] = false; b2_dp[$w] = false;
            b3_pow[$w] = 1; b3_lam[$w] = 0; b3_x[$w] = wx[$w]; b3_h1[$w] = h1[$w]; b3_h2[$w] = h2[$w]; b3_h3[$w] = h3[$w]; b3_pe[$w] = pend_esc[$w]; b3_esc[$w] = false; b3_dp[$w] = false;
            if MODE == 1 || MODE == 3 {
                b1_h4[$w] = h4[$w]; b1_h5[$w] = h5[$w]; b1_h6[$w] = h6[$w]; b1_h7[$w] = h7[$w];
                b2_h4[$w] = h4[$w]; b2_h5[$w] = h5[$w]; b2_h6[$w] = h6[$w]; b2_h7[$w] = h7[$w];
                b3_h4[$w] = h4[$w]; b3_h5[$w] = h5[$w]; b3_h6[$w] = h6[$w]; b3_h7[$w] = h7[$w];
            }
            if MODE == 3 {
                b1_h8[$w] = h8[$w]; b2_h8[$w] = h8[$w]; b3_h8[$w] = h8[$w];
            }
            in_trap[$w] = 0;
        }};
    }

    macro_rules! reset_w {
        ($w:expr, $rng:expr) => {{
            let (x, y, a, b) = spawn_walker(c, q, $rng);
            wx[$w] = x; wy[$w] = y; wa[$w] = a; wb[$w] = b;
            h0[$w] = x; h1[$w] = u64::MAX; h2[$w] = u64::MAX; h3[$w] = u64::MAX;
            if MODE == 1 || MODE == 3 {
                h4[$w] = u64::MAX; h5[$w] = u64::MAX; h6[$w] = u64::MAX; h7[$w] = u64::MAX;
            }
            if MODE == 3 {
                h8[$w] = u64::MAX;
            }
            pend_esc[$w] = false;
            since_dp[$w] = 0;
            reset_brent!($w);
        }};
    }
    for w in 0..W { reset_w!(w, &mut start_rng); }

    let mut dp_map: HashMap<u64, (u64, u64)> = HashMap::with_capacity(if db <= 18 { 4096 } else { 512 });
    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut useless_dps: u64 = 0;
    let mut escapes: u64 = 0;
    let mut cap_restarts: u64 = 0;
    let mut lag58_respawns: u64 = 0;
    let mut useless_dp_respawns: u64 = 0;
    let mut brent_rescues: u64 = 0;
    let mut degen: u64 = 0;

    let mut pure_p = [0u64; 8];
    let mut chase_p = [0u64; 8];
    let mut dp_traps: u64 = 0;
    let mut dead_adds_pure: u64 = 0;
    let mut dead_adds_chase: u64 = 0;
    let mut max_period: u64 = 0;
    let mut trace_xor: u64 = 0;

    let mut j_idx = [0usize; W];
    let mut dx = [0u64; W];
    let mut dy = [0u64; W];
    let mut inv_dx = [0u64; W];
    let mut nx = [0u64; W];
    let mut ny = [0u64; W];
    let mut na = [0u64; W];
    let mut nb = [0u64; W];
    let mut took_esc = [false; W];

    let step_limit = if trace_steps > 0 { trace_steps } else { max_adds };

    while adds < step_limit {
        let mut any_zero = false;
        for w in 0..W {
            let base = part_idx(wx[w], j_mask);
            let k = if pend_esc[w] {
                pend_esc[w] = false;
                took_esc[w] = true;
                escapes += 1;
                (base + 1) & (j_size - 1)
            } else {
                took_esc[w] = false;
                base
            };
            j_idx[w] = k;
            let d = f.sub(jx[k], wx[w]);
            dx[w] = d;
            dy[w] = f.sub(jy[k], wy[w]);
            if d == 0 { any_zero = true; }
        }

        if !any_zero {
            batch_inv_32(&f, &dx, &mut inv_dx);
            for w in 0..W {
                let k = j_idx[w];
                let lam = f.mul(dy[w], inv_dx[w]);
                let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[k]);
                let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                let a3 = add_r(wa[w], ja[k], c.r);
                let b3 = add_r(wb[w], jb[k], c.r);
                let (yf, af, bf) = fold_point(&f, c.r, y3, a3, b3);
                nx[w] = x3; ny[w] = yf; na[w] = af; nb[w] = bf;
            }
        } else {
            let mut dx_safe = dx;
            for w in 0..W { if dx_safe[w] == 0 { dx_safe[w] = 1; } }
            batch_inv_32(&f, &dx_safe, &mut inv_dx);
            for w in 0..W {
                let k = j_idx[w];
                let (x3, y3, a3, b3) = if dx[w] != 0 {
                    let lam = f.mul(dy[w], inv_dx[w]);
                    let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[k]);
                    let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                    (x3, y3, add_r(wa[w], ja[k], c.r), add_r(wb[w], jb[k], c.r))
                } else {
                    degen += 1;
                    if let Some((x, y)) = c.add_aff(Some((wx[w], wy[w])), Some((jx[k], jy[k]))) {
                        (x, y, add_r(wa[w], ja[k], c.r), add_r(wb[w], jb[k], c.r))
                    } else {
                        nx[w] = u64::MAX;
                        continue;
                    }
                };
                let (yf, af, bf) = fold_point(&f, c.r, y3, a3, b3);
                nx[w] = x3; ny[w] = yf; na[w] = af; nb[w] = bf;
            }
        }

        for w in 0..W {
            adds += 1;
            if in_trap[w] == 1 {
                dead_adds_pure += 1;
            } else if in_trap[w] == 2 {
                dead_adds_chase += 1;
            }
            let xr = nx[w];
            if trace_steps > 0 {
                trace_xor = trace_xor.rotate_left(7) ^ xr ^ (adds << 1);
            }
            if xr == u64::MAX {
                reset_w!(w, &mut esc_rng);
                continue;
            }
            wx[w] = xr; wy[w] = ny[w]; wa[w] = na[w]; wb[w] = nb[w];
            since_dp[w] += 1;

            let is_dp = (xr & dp_mask) == 0;
            if is_dp {
                dps += 1;
                since_dp[w] = 0;
                let af = wa[w]; let bf = wb[w];
                if let Some(&(a0, b0)) = dp_map.get(&xr) {
                    if b0 != bf {
                        if trace_steps == 0 {
                            let num = sub_r(af, a0, c.r);
                            let den = sub_r(b0, bf, c.r);
                            let k_rec = ((num as u128 * modinv_u64(den, c.r) as u128) % c.r as u128) as u64;
                            let dead_walkers_end = in_trap.iter().filter(|&&v| v != 0).count() as u64;
                            return RunResult {
                                adds, dps, entries: dp_map.len() as u64, useless_dps, escapes,
                                cap_restarts, lag58_respawns, useless_dp_respawns, brent_rescues,
                                degen, k_rec, solved: true,
                                pure_p, chase_p, dp_traps, dead_adds_pure, dead_adds_chase,
                                dead_walkers_end, max_period, trace_xor,
                            };
                        }
                    } else {
                        useless_dps += 1;
                        if MODE == 1 {
                            useless_dp_respawns += 1;
                            reset_w!(w, &mut esc_rng);
                            continue;
                        }
                    }
                } else {
                    dp_map.insert(xr, (af, bf));
                }
            }

            if since_dp[w] >= cap_limit {
                cap_restarts += 1;
                reset_w!(w, &mut esc_rng);
                continue;
            }

            if MODE == 1 {
                let hit58 = (xr == h4[w]) | (xr == h5[w]) | (xr == h6[w]) | (xr == h7[w]);
                if hit58 {
                    lag58_respawns += 1;
                    reset_w!(w, &mut esc_rng);
                    continue;
                }
            } else if MODE == 3 {
                let hit58_2 = ((xr == h4[w]) & (h0[w] == h5[w]))
                    | ((xr == h5[w]) & (h0[w] == h6[w]))
                    | ((xr == h6[w]) & (h0[w] == h7[w]))
                    | ((xr == h7[w]) & (h0[w] == h8[w]));
                if hit58_2 {
                    lag58_respawns += 1;
                    reset_w!(w, &mut esc_rng);
                    continue;
                }
            }

            let hit24 = (xr == h1[w]) | (xr == h2[w]) | (xr == h3[w]);
            if MODE == 3 {
                h8[w] = h7[w];
            }
            if MODE == 1 || MODE == 3 {
                h7[w] = h6[w]; h6[w] = h5[w]; h5[w] = h4[w]; h4[w] = h3[w];
            }
            h3[w] = h2[w]; h2[w] = h1[w]; h1[w] = h0[w]; h0[w] = xr;
            if hit24 { pend_esc[w] = true; }

            if in_trap[w] == 0 {
                let mut found_per: u64 = 0;
                let mut found_esc = false;
                let mut found_dp = false;

                b1_lam[w] += 1;
                if took_esc[w] { b1_esc[w] = true; }
                if is_dp { b1_dp[w] = true; }
                let m1 = xr == b1_x[w] && h1[w] == b1_h1[w] && h2[w] == b1_h2[w] && h3[w] == b1_h3[w] && pend_esc[w] == b1_pe[w]
                    && ((MODE != 1 && MODE != 3) || (h4[w] == b1_h4[w] && h5[w] == b1_h5[w] && h6[w] == b1_h6[w] && h7[w] == b1_h7[w]))
                    && (MODE != 3 || h8[w] == b1_h8[w]);
                if m1 {
                    found_per = b1_lam[w]; found_esc = b1_esc[w]; found_dp = b1_dp[w];
                } else if b1_lam[w] == b1_pow[w] {
                    b1_x[w] = xr; b1_h1[w] = h1[w]; b1_h2[w] = h2[w]; b1_h3[w] = h3[w]; b1_pe[w] = pend_esc[w];
                    if MODE == 1 || MODE == 3 { b1_h4[w] = h4[w]; b1_h5[w] = h5[w]; b1_h6[w] = h6[w]; b1_h7[w] = h7[w]; }
                    if MODE == 3 { b1_h8[w] = h8[w]; }
                    if b1_pow[w] < 64 { b1_pow[w] <<= 1; }
                    b1_lam[w] = 0; b1_esc[w] = false; b1_dp[w] = false;
                }

                b2_lam[w] += 1;
                if took_esc[w] { b2_esc[w] = true; }
                if is_dp { b2_dp[w] = true; }
                let m2 = found_per == 0 && xr == b2_x[w] && h1[w] == b2_h1[w] && h2[w] == b2_h2[w] && h3[w] == b2_h3[w] && pend_esc[w] == b2_pe[w]
                    && ((MODE != 1 && MODE != 3) || (h4[w] == b2_h4[w] && h5[w] == b2_h5[w] && h6[w] == b2_h6[w] && h7[w] == b2_h7[w]))
                    && (MODE != 3 || h8[w] == b2_h8[w]);
                if m2 {
                    found_per = b2_lam[w]; found_esc = b2_esc[w]; found_dp = b2_dp[w];
                } else if b2_lam[w] == b2_pow[w] {
                    b2_x[w] = xr; b2_h1[w] = h1[w]; b2_h2[w] = h2[w]; b2_h3[w] = h3[w]; b2_pe[w] = pend_esc[w];
                    if MODE == 1 || MODE == 3 { b2_h4[w] = h4[w]; b2_h5[w] = h5[w]; b2_h6[w] = h6[w]; b2_h7[w] = h7[w]; }
                    if MODE == 3 { b2_h8[w] = h8[w]; }
                    if b2_pow[w] < 16384 { b2_pow[w] <<= 1; }
                    b2_lam[w] = 0; b2_esc[w] = false; b2_dp[w] = false;
                }

                b3_lam[w] += 1;
                if took_esc[w] { b3_esc[w] = true; }
                if is_dp { b3_dp[w] = true; }
                let m3 = found_per == 0 && xr == b3_x[w] && h1[w] == b3_h1[w] && h2[w] == b3_h2[w] && h3[w] == b3_h3[w] && pend_esc[w] == b3_pe[w]
                    && ((MODE != 1 && MODE != 3) || (h4[w] == b3_h4[w] && h5[w] == b3_h5[w] && h6[w] == b3_h6[w] && h7[w] == b3_h7[w]))
                    && (MODE != 3 || h8[w] == b3_h8[w]);
                if m3 {
                    found_per = b3_lam[w]; found_esc = b3_esc[w]; found_dp = b3_dp[w];
                } else if b3_lam[w] == b3_pow[w] {
                    b3_x[w] = xr; b3_h1[w] = h1[w]; b3_h2[w] = h2[w]; b3_h3[w] = h3[w]; b3_pe[w] = pend_esc[w];
                    if MODE == 1 || MODE == 3 { b3_h4[w] = h4[w]; b3_h5[w] = h5[w]; b3_h6[w] = h6[w]; b3_h7[w] = h7[w]; }
                    if MODE == 3 { b3_h8[w] = h8[w]; }
                    b3_pow[w] <<= 1;
                    b3_lam[w] = 0; b3_esc[w] = false; b3_dp[w] = false;
                }

                if found_per != 0 {
                    if found_per > max_period { max_period = found_per; }
                    if found_dp { dp_traps += 1; }
                    let bk = period_bucket(found_per);
                    if found_esc {
                        in_trap[w] = 2;
                        chase_p[bk] += 1;
                    } else {
                        in_trap[w] = 1;
                        pure_p[bk] += 1;
                    }
                    if MODE == 2 {
                        brent_rescues += 1;
                        reset_w!(w, &mut esc_rng);
                    }
                }
            }
        }
    }

    let dead_walkers_end = in_trap.iter().filter(|&&v| v != 0).count() as u64;
    RunResult {
        adds, dps, entries: dp_map.len() as u64, useless_dps, escapes,
        cap_restarts, lag58_respawns, useless_dp_respawns, brent_rescues,
        degen, k_rec: 0, solved: false,
        pure_p, chase_p, dp_traps, dead_adds_pure, dead_adds_chase,
        dead_walkers_end, max_period, trace_xor,
    }
}

struct Job {
    curve_idx: usize,
    target_idx: usize,
    target_n: u64,
    j_size: usize,
    db: u32,
    mode: u8,
    seed: u64,
    max_adds: u64,
    trace_steps: u64,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 5 {
        eprintln!("Usage: t2361_engine <curves.tsv> <jobs.tsv> <out.tsv> <threads>");
        std::process::exit(1);
    }
    let mut curves = Vec::new();
    for line in BufReader::new(File::open(&args[1]).unwrap()).lines() {
        let l = line.unwrap();
        if l.is_empty() || l.starts_with('#') { continue; }
        let p: Vec<&str> = l.split('\t').collect();
        curves.push(Curve {
            f: PmField::new(p[1].parse().unwrap()),
            r: p[3].parse().unwrap(),
            px: p[4].parse().unwrap(),
            py: p[5].parse().unwrap(),
        });
    }
    let mut jobs = Vec::new();
    for line in BufReader::new(File::open(&args[2]).unwrap()).lines() {
        let l = line.unwrap();
        if l.is_empty() || l.starts_with('#') { continue; }
        let p: Vec<&str> = l.split('\t').collect();
        jobs.push(Job {
            curve_idx: p[0].parse().unwrap(),
            target_idx: p[1].parse().unwrap(),
            target_n: p[2].parse().unwrap(),
            j_size: p[3].parse().unwrap(),
            db: p[4].parse().unwrap(),
            mode: p[5].parse().unwrap(),
            seed: p[6].parse().unwrap(),
            max_adds: p[7].parse().unwrap(),
            trace_steps: if p.len() > 8 { p[8].parse().unwrap() } else { 0 },
        });
    }
    let n_threads: usize = args[4].parse().unwrap();
    let curves = Arc::new(curves);
    let jobs = Arc::new(jobs);
    let next_idx = Arc::new(Mutex::new(0usize));
    let results: Arc<Mutex<Vec<(usize, RunResult)>>> = Arc::new(Mutex::new(Vec::with_capacity(jobs.len())));

    let t0 = Instant::now();
    let mut handles = Vec::new();
    for _ in 0..n_threads {
        let curves = Arc::clone(&curves);
        let jobs = Arc::clone(&jobs);
        let next_idx = Arc::clone(&next_idx);
        let results = Arc::clone(&results);
        handles.push(thread::spawn(move || {
            loop {
                let i = {
                    let mut g = next_idx.lock().unwrap();
                    let cur = *g;
                    if cur >= jobs.len() { break; }
                    *g += 1;
                    cur
                };
                let job = &jobs[i];
                let res = match job.mode {
                    1 => run_instance::<1>(&curves[job.curve_idx], job.target_n, job.j_size, job.db, job.seed, job.max_adds, job.trace_steps),
                    2 => run_instance::<2>(&curves[job.curve_idx], job.target_n, job.j_size, job.db, job.seed, job.max_adds, job.trace_steps),
                    3 => run_instance::<3>(&curves[job.curve_idx], job.target_n, job.j_size, job.db, job.seed, job.max_adds, job.trace_steps),
                    _ => panic!("Invalid mode {}", job.mode),
                };
                results.lock().unwrap().push((i, res));
            }
        }));
    }
    for h in handles { h.join().unwrap(); }
    let elapsed = t0.elapsed().as_secs_f64();

    let mut out_rows = results.lock().unwrap();
    out_rows.sort_by_key(|x| x.0);
    let mut w = BufWriter::new(File::create(&args[3]).unwrap());
    writeln!(
        w,
        "curve\ttarget\tJ\tDB\tmode\tseed\tadds\tdps\tentries\tuseless_dps\tescapes\tcap_restarts\tlag58_respawns\tuseless_dp_respawns\tbrent_rescues\tdegen\tk_rec\tsolved\tpure_p2\tpure_p3\tpure_p4\tpure_p5\tpure_p6\tpure_p7\tpure_p8\tpure_pgt8\tchase_p2\tchase_p3\tchase_p4\tchase_p5\tchase_p6\tchase_p7\tchase_p8\tchase_pgt8\tdp_traps\tdead_adds_pure\tdead_adds_chase\tdead_walkers_end\tmax_period\ttrace_xor"
    ).unwrap();
    let mut tot_adds: u64 = 0;
    let mut tot_solved: usize = 0;
    for (i, r) in out_rows.iter() {
        let j = &jobs[*i];
        tot_adds += r.adds;
        if r.solved { tot_solved += 1; }
        writeln!(
            w,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            j.curve_idx, j.target_idx, j.j_size, j.db, j.mode, j.seed,
            r.adds, r.dps, r.entries, r.useless_dps, r.escapes, r.cap_restarts,
            r.lag58_respawns, r.useless_dp_respawns, r.brent_rescues, r.degen,
            r.k_rec, if r.solved { 1 } else { 0 },
            r.pure_p[0], r.pure_p[1], r.pure_p[2], r.pure_p[3], r.pure_p[4], r.pure_p[5], r.pure_p[6], r.pure_p[7],
            r.chase_p[0], r.chase_p[1], r.chase_p[2], r.chase_p[3], r.chase_p[4], r.chase_p[5], r.chase_p[6], r.chase_p[7],
            r.dp_traps, r.dead_adds_pure, r.dead_adds_chase, r.dead_walkers_end,
            r.max_period, r.trace_xor
        ).unwrap();
    }
    w.flush().unwrap();
    eprintln!(
        "Done {} jobs ({} solved), {} adds in {:.2}s ({:.2} M adds/s)",
        out_rows.len(),
        tot_solved,
        tot_adds,
        elapsed,
        (tot_adds as f64) / (elapsed * 1e6)
    );
}
