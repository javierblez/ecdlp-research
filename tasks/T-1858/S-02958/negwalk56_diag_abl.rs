use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const W: usize = 64;
const J: usize = 256;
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
fn part_idx(x: u64) -> usize {
    let mut z = x.wrapping_mul(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    ((z ^ (z >> 31)) & (J as u64 - 1)) as usize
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
fn batch_inv_64(f: &PmField, dx: &[u64; W], inv_dx: &mut [u64; W]) {
    let mut p0 = [0u64; 16];
    let mut p1 = [0u64; 16];
    let mut p2 = [0u64; 16];
    let mut p3 = [0u64; 16];
    p0[0] = dx[0]; p1[0] = dx[16]; p2[0] = dx[32]; p3[0] = dx[48];
    for i in 1..16 {
        p0[i] = f.mul(p0[i - 1], dx[i]);
        p1[i] = f.mul(p1[i - 1], dx[16 + i]);
        p2[i] = f.mul(p2[i - 1], dx[32 + i]);
        p3[i] = f.mul(p3[i - 1], dx[48 + i]);
    }
    let q01 = f.mul(p0[15], p1[15]);
    let q23 = f.mul(p2[15], p3[15]);
    let tot = f.mul(q01, q23);
    let inv_tot = f.inv(tot);
    let inv_01 = f.mul(inv_tot, q23);
    let inv_23 = f.mul(inv_tot, q01);
    let mut i0 = f.mul(inv_01, p1[15]);
    let mut i1 = f.mul(inv_01, p0[15]);
    let mut i2 = f.mul(inv_23, p3[15]);
    let mut i3 = f.mul(inv_23, p2[15]);
    for i in (1..16).rev() {
        inv_dx[i]      = f.mul(i0, p0[i - 1]); i0 = f.mul(i0, dx[i]);
        inv_dx[16 + i] = f.mul(i1, p1[i - 1]); i1 = f.mul(i1, dx[16 + i]);
        inv_dx[32 + i] = f.mul(i2, p2[i - 1]); i2 = f.mul(i2, dx[32 + i]);
        inv_dx[48 + i] = f.mul(i3, p3[i - 1]); i3 = f.mul(i3, dx[48 + i]);
    }
    inv_dx[0] = i0; inv_dx[16] = i1; inv_dx[32] = i2; inv_dx[48] = i3;
}

struct RunResult {
    adds: u64,
    dps: u64,
    entries: u64,
    useless_dps: u64,
    escapes: u64,
    cap_restarts: u64,
    degen: u64,
    k_rec: u64,
    solved: bool,
    // Diagnostics / ablation
    pure_traps: u64,
    chase_traps: u64,
    dp_traps: u64,
    dead_adds_pure: u64,
    dead_adds_chase: u64,
    dead_walkers_end: u64,
    brent_rescues: u64,
    p_le8: u64,
    p_9_32: u64,
    p_33_256: u64,
    p_gt256: u64,
    max_period: u64,
}

#[inline(never)]
fn run_instance(
    c: &Curve,
    target_n: u64,
    db: u32,
    em: u8,
    seed: u64,
    max_adds: u64,
    rescue_mode: u8, // 0 = passive diagnostic only (exact baseline walk), 1 = Brent trap rescue
) -> RunResult {
    let f = c.f;
    let q = c.mul_aff(target_n, Some((c.px, c.py))).unwrap();

    let mut tab_rng = SplitMix64::new(seed ^ 0x517cc1b727220a95);
    let mut start_rng = SplitMix64::new(seed ^ 0xa5a5a5a55a5a5a5a);
    let mut esc_rng = SplitMix64::new(seed ^ 0x123456789abcdef0);

    let mut jx = [0u64; J];
    let mut jy = [0u64; J];
    let mut ja = [0u64; J];
    let mut jb = [0u64; J];
    for k in 0..J {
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
    let mut pend_esc = [false; W];
    let mut since_dp = [0u64; W];

    // 3-tier exact Brent cycle detector per walker on deterministic state (wx==h0, h1, h2, h3, pend_esc):
    //   Tier 1: capped at pow=64 (catches period <= 64 within <= 64+L steps)
    //   Tier 2: capped at pow=16384 (catches period <= 16384 within <= 16384+L steps)
    //   Tier 3: uncapped (catches any period > 16384)
    let mut b1_pow = [1u64; W]; let mut b1_lam = [0u64; W];
    let mut b1_x = [u64::MAX; W]; let mut b1_h1 = [u64::MAX; W]; let mut b1_h2 = [u64::MAX; W]; let mut b1_h3 = [u64::MAX; W];
    let mut b1_pe = [false; W]; let mut b1_esc = [false; W]; let mut b1_dp = [false; W];

    let mut b2_pow = [1u64; W]; let mut b2_lam = [0u64; W];
    let mut b2_x = [u64::MAX; W]; let mut b2_h1 = [u64::MAX; W]; let mut b2_h2 = [u64::MAX; W]; let mut b2_h3 = [u64::MAX; W];
    let mut b2_pe = [false; W]; let mut b2_esc = [false; W]; let mut b2_dp = [false; W];

    let mut b3_pow = [1u64; W]; let mut b3_lam = [0u64; W];
    let mut b3_x = [u64::MAX; W]; let mut b3_h1 = [u64::MAX; W]; let mut b3_h2 = [u64::MAX; W]; let mut b3_h3 = [u64::MAX; W];
    let mut b3_pe = [false; W]; let mut b3_esc = [false; W]; let mut b3_dp = [false; W];

    let mut in_trap = [0u8; W]; // 0 = live, 1 = pure trap, 2 = chase trap

    macro_rules! reset_brent {
        ($w:expr) => {{
            b1_pow[$w] = 1; b1_lam[$w] = 0; b1_x[$w] = wx[$w]; b1_h1[$w] = h1[$w]; b1_h2[$w] = h2[$w]; b1_h3[$w] = h3[$w]; b1_pe[$w] = pend_esc[$w]; b1_esc[$w] = false; b1_dp[$w] = false;
            b2_pow[$w] = 1; b2_lam[$w] = 0; b2_x[$w] = wx[$w]; b2_h1[$w] = h1[$w]; b2_h2[$w] = h2[$w]; b2_h3[$w] = h3[$w]; b2_pe[$w] = pend_esc[$w]; b2_esc[$w] = false; b2_dp[$w] = false;
            b3_pow[$w] = 1; b3_lam[$w] = 0; b3_x[$w] = wx[$w]; b3_h1[$w] = h1[$w]; b3_h2[$w] = h2[$w]; b3_h3[$w] = h3[$w]; b3_pe[$w] = pend_esc[$w]; b3_esc[$w] = false; b3_dp[$w] = false;
            in_trap[$w] = 0;
        }};
    }

    macro_rules! reset_w {
        ($w:expr, $rng:expr) => {{
            let (x, y, a, b) = spawn_walker(c, q, $rng);
            wx[$w] = x; wy[$w] = y; wa[$w] = a; wb[$w] = b;
            h0[$w] = x; h1[$w] = u64::MAX; h2[$w] = u64::MAX; h3[$w] = u64::MAX;
            pend_esc[$w] = false;
            since_dp[$w] = 0;
            reset_brent!($w);
        }};
    }
    for w in 0..W { reset_w!(w, &mut start_rng); }

    let mut dp_map: HashMap<u64, (u64, u64)> = HashMap::with_capacity(65536);
    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut useless_dps: u64 = 0;
    let mut escapes: u64 = 0;
    let mut cap_restarts: u64 = 0;
    let mut degen: u64 = 0;

    let mut pure_traps: u64 = 0;
    let mut chase_traps: u64 = 0;
    let mut dp_traps: u64 = 0;
    let mut dead_adds_pure: u64 = 0;
    let mut dead_adds_chase: u64 = 0;
    let mut brent_rescues: u64 = 0;
    let mut p_le8: u64 = 0;
    let mut p_9_32: u64 = 0;
    let mut p_33_256: u64 = 0;
    let mut p_gt256: u64 = 0;
    let mut max_period: u64 = 0;

    let mut j_idx = [0usize; W];
    let mut dx = [0u64; W];
    let mut dy = [0u64; W];
    let mut inv_dx = [0u64; W];
    let mut nx = [0u64; W];
    let mut ny = [0u64; W];
    let mut na = [0u64; W];
    let mut nb = [0u64; W];
    let mut took_esc = [false; W];

    while adds < max_adds {
        let mut any_zero = false;
        for w in 0..W {
            let base = part_idx(wx[w]);
            let k = if pend_esc[w] {
                pend_esc[w] = false;
                took_esc[w] = true;
                escapes += 1;
                if em == 1 {
                    let r0 = esc_rng.next_mod((J - 1) as u64) as usize;
                    if r0 >= base { r0 + 1 } else { r0 }
                } else {
                    (base + 1) & (J - 1)
                }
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
            batch_inv_64(&f, &dx, &mut inv_dx);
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
            batch_inv_64(&f, &dx_safe, &mut inv_dx);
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
                        let num = sub_r(af, a0, c.r);
                        let den = sub_r(b0, bf, c.r);
                        let k_rec = ((num as u128 * modinv_u64(den, c.r) as u128) % c.r as u128) as u64;
                        let dead_walkers_end = in_trap.iter().filter(|&&v| v != 0).count() as u64;
                        return RunResult {
                            adds, dps, entries: dp_map.len() as u64, useless_dps, escapes,
                            cap_restarts, degen, k_rec, solved: true,
                            pure_traps, chase_traps, dp_traps, dead_adds_pure, dead_adds_chase,
                            dead_walkers_end, brent_rescues,
                            p_le8, p_9_32, p_33_256, p_gt256, max_period,
                        };
                    } else {
                        useless_dps += 1;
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

            let hit = (xr == h1[w]) | (xr == h2[w]) | (xr == h3[w]);
            h3[w] = h2[w]; h2[w] = h1[w]; h1[w] = h0[w]; h0[w] = xr;
            if hit { pend_esc[w] = true; }

            // 3-tier Brent state check (exact deterministic state (wx==h0, h1, h2, h3, pend_esc))
            if in_trap[w] == 0 {
                let mut found_per: u64 = 0;
                let mut found_esc = false;
                let mut found_dp = false;

                b1_lam[w] += 1;
                if took_esc[w] { b1_esc[w] = true; }
                if is_dp { b1_dp[w] = true; }
                if xr == b1_x[w] && h1[w] == b1_h1[w] && h2[w] == b1_h2[w] && h3[w] == b1_h3[w] && pend_esc[w] == b1_pe[w] {
                    found_per = b1_lam[w]; found_esc = b1_esc[w]; found_dp = b1_dp[w];
                } else if b1_lam[w] == b1_pow[w] {
                    b1_x[w] = xr; b1_h1[w] = h1[w]; b1_h2[w] = h2[w]; b1_h3[w] = h3[w]; b1_pe[w] = pend_esc[w];
                    if b1_pow[w] < 64 { b1_pow[w] <<= 1; }
                    b1_lam[w] = 0; b1_esc[w] = false; b1_dp[w] = false;
                }

                b2_lam[w] += 1;
                if took_esc[w] { b2_esc[w] = true; }
                if is_dp { b2_dp[w] = true; }
                if found_per == 0 && xr == b2_x[w] && h1[w] == b2_h1[w] && h2[w] == b2_h2[w] && h3[w] == b2_h3[w] && pend_esc[w] == b2_pe[w] {
                    found_per = b2_lam[w]; found_esc = b2_esc[w]; found_dp = b2_dp[w];
                } else if b2_lam[w] == b2_pow[w] {
                    b2_x[w] = xr; b2_h1[w] = h1[w]; b2_h2[w] = h2[w]; b2_h3[w] = h3[w]; b2_pe[w] = pend_esc[w];
                    if b2_pow[w] < 16384 { b2_pow[w] <<= 1; }
                    b2_lam[w] = 0; b2_esc[w] = false; b2_dp[w] = false;
                }

                b3_lam[w] += 1;
                if took_esc[w] { b3_esc[w] = true; }
                if is_dp { b3_dp[w] = true; }
                if found_per == 0 && xr == b3_x[w] && h1[w] == b3_h1[w] && h2[w] == b3_h2[w] && h3[w] == b3_h3[w] && pend_esc[w] == b3_pe[w] {
                    found_per = b3_lam[w]; found_esc = b3_esc[w]; found_dp = b3_dp[w];
                } else if b3_lam[w] == b3_pow[w] {
                    b3_x[w] = xr; b3_h1[w] = h1[w]; b3_h2[w] = h2[w]; b3_h3[w] = h3[w]; b3_pe[w] = pend_esc[w];
                    b3_pow[w] <<= 1;
                    b3_lam[w] = 0; b3_esc[w] = false; b3_dp[w] = false;
                }

                if found_per != 0 {
                    if found_per > max_period { max_period = found_per; }
                    if found_per <= 8 { p_le8 += 1; }
                    else if found_per <= 32 { p_9_32 += 1; }
                    else if found_per <= 256 { p_33_256 += 1; }
                    else { p_gt256 += 1; }
                    if found_dp { dp_traps += 1; }
                    if found_esc {
                        chase_traps += 1;
                        in_trap[w] = 2;
                    } else {
                        pure_traps += 1;
                        in_trap[w] = 1;
                    }
                    if rescue_mode == 1 {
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
        cap_restarts, degen, k_rec: 0, solved: false,
        pure_traps, chase_traps, dp_traps, dead_adds_pure, dead_adds_chase,
        dead_walkers_end, brent_rescues,
        p_le8, p_9_32, p_33_256, p_gt256, max_period,
    }
}

struct Job {
    curve_idx: usize,
    target_idx: usize,
    target_n: u64,
    db: u32,
    em: u8,
    seed: u64,
    max_adds: u64,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 6 {
        eprintln!("Usage: negwalk56_diag_abl <curves.tsv> <jobs.tsv> <out.tsv> <threads> <rescue_mode:0|1>");
        std::process::exit(1);
    }
    let rescue_mode: u8 = args[5].parse().unwrap();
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
            db: p[3].parse().unwrap(),
            em: p[4].parse().unwrap(),
            seed: p[5].parse().unwrap(),
            max_adds: p[6].parse().unwrap(),
        });
    }
    let n_threads: usize = args[4].parse().unwrap();
    let curves = Arc::new(curves);
    let jobs = Arc::new(jobs);
    let next_idx = Arc::new(Mutex::new(0usize));
    let results = Arc::new(Mutex::new(Vec::<(usize, String)>::with_capacity(jobs.len())));
    let t0 = Instant::now();

    let mut handles = Vec::new();
    for _ in 0..n_threads {
        let curves = Arc::clone(&curves);
        let jobs = Arc::clone(&jobs);
        let next_idx = Arc::clone(&next_idx);
        let results = Arc::clone(&results);
        handles.push(thread::spawn(move || {
            loop {
                let idx = {
                    let mut g = next_idx.lock().unwrap();
                    if *g >= jobs.len() { break; }
                    let i = *g;
                    *g += 1;
                    i
                };
                let job = &jobs[idx];
                let c = &curves[job.curve_idx];
                let res = run_instance(c, job.target_n, job.db, job.em, job.seed, job.max_adds, rescue_mode);
                let line = format!(
                    "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    job.curve_idx, job.target_idx, job.db, job.em,
                    res.adds, res.dps, res.entries, res.useless_dps,
                    res.escapes, res.cap_restarts, res.degen, res.k_rec,
                    if res.solved { 1 } else { 0 },
                    res.pure_traps, res.chase_traps, res.dp_traps,
                    res.dead_adds_pure, res.dead_adds_chase, res.dead_walkers_end,
                    res.brent_rescues, res.p_le8, res.p_9_32, res.p_33_256, res.p_gt256, res.max_period
                );
                results.lock().unwrap().push((idx, line));
            }
        }));
    }
    for h in handles { h.join().unwrap(); }

    let mut res = results.lock().unwrap();
    res.sort_by_key(|x| x.0);
    let mut out = BufWriter::new(File::create(&args[3]).unwrap());
    writeln!(
        out,
        "#curve_idx\ttarget_idx\tdb\tem\tadds\tdps\tentries\tuseless_dps\tescapes\tcap_restarts\tdegen\tk_rec\tsolved\tpure_traps\tchase_traps\tdp_traps\tdead_adds_pure\tdead_adds_chase\tdead_walkers_end\tbrent_rescues\tp_le8\tp_9_32\tp_33_256\tp_gt256\tmax_period"
    ).unwrap();
    let mut total_adds: u64 = 0;
    for (_, line) in res.iter() {
        writeln!(out, "{}", line).unwrap();
        let p: Vec<&str> = line.split('\t').collect();
        total_adds += p[4].parse::<u64>().unwrap();
    }
    out.flush().unwrap();
    let dt = t0.elapsed().as_secs_f64();
    eprintln!("Completed {} jobs (mode={}), {} adds in {:.2}s ({:.2} M adds/s)", jobs.len(), rescue_mode, total_adds, dt, (total_adds as f64 / 1e6) / dt);
}
