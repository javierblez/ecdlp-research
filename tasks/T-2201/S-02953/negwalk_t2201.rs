use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::{Arc, Mutex};
use std::thread;

const W: usize = 64;
const J: usize = 256;

#[derive(Clone, Copy)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline(always)]
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn next_mod(&mut self, m: u64) -> u64 {
        self.next_u64() % m
    }
}

#[derive(Clone, Copy)]
struct MontField {
    p: u64,
    half_p: u64,
    n0: u64,
    r1: u64,
    r2: u64,
}

impl MontField {
    fn new(p: u64) -> Self {
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv)));
        }
        let n0 = inv.wrapping_neg();
        let r1 = ((1u128 << 64) % (p as u128)) as u64;
        let r2 = (((r1 as u128) * (r1 as u128)) % (p as u128)) as u64;
        Self { p, half_p: (p - 1) >> 1, n0, r1, r2 }
    }
    #[inline(always)]
    fn red(&self, t: u128) -> u64 {
        let m = (t as u64).wrapping_mul(self.n0);
        let u = ((t + (m as u128) * (self.p as u128)) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        self.red((a as u128) * (b as u128))
    }
    #[inline(always)]
    fn to_mont(&self, a: u64) -> u64 {
        self.mul(a % self.p, self.r2)
    }
    #[inline(always)]
    fn from_mont(&self, a: u64) -> u64 {
        self.red(a as u128)
    }
    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }
    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + self.p - b }
    }
    #[inline(always)]
    fn neg(&self, a: u64) -> u64 {
        if a == 0 { 0 } else { self.p - a }
    }
    #[inline]
    fn pow(&self, mut base: u64, mut exp: u64) -> u64 {
        let mut res = self.r1;
        while exp > 0 {
            if (exp & 1) != 0 { res = self.mul(res, base); }
            base = self.mul(base, base);
            exp >>= 1;
        }
        res
    }
    #[inline]
    fn inv(&self, a: u64) -> u64 {
        // Fast extended Euclidean on raw value -> to_mont
        let raw = self.from_mont(a);
        let inv_raw = modinv_u64(raw, self.p);
        self.to_mont(inv_raw)
    }
}

#[derive(Clone, Copy)]
struct Curve {
    set_id: usize,
    f: MontField,
    a_m: u64,
    r: u64,
    px_m: u64,
    py_m: u64,
}

impl Curve {
    fn new(set_id: usize, p: u64, a: u64, r: u64, px: u64, py: u64) -> Self {
        let f = MontField::new(p);
        Self { set_id, f, a_m: f.to_mont(a), r, px_m: f.to_mont(px), py_m: f.to_mont(py) }
    }
    fn add_aff_m(&self, p1: Option<(u64, u64)>, p2: Option<(u64, u64)>) -> Option<(u64, u64)> {
        let (x1, y1) = match p1 { Some(v) => v, None => return p2 };
        let (x2, y2) = match p2 { Some(v) => v, None => return p1 };
        let f = self.f;
        if x1 == x2 {
            if f.add(y1, y2) == 0 { return None; }
            let x1_2 = f.mul(x1, x1);
            let num = f.add(f.add(f.add(x1_2, x1_2), x1_2), self.a_m);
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
    fn mul_aff_m(&self, mut k: u64, mut base: Option<(u64, u64)>) -> Option<(u64, u64)> {
        let mut res = None;
        while k > 0 {
            if (k & 1) != 0 { res = self.add_aff_m(res, base); }
            base = self.add_aff_m(base, base);
            k >>= 1;
        }
        res
    }
}

#[inline(always)]
fn add_r(a: u64, b: u64, r: u64) -> u64 {
    let s = a + b;
    if s >= r { s - r } else { s }
}
#[inline(always)]
fn sub_r(a: u64, b: u64, r: u64) -> u64 {
    if a >= b { a - b } else { a + r - b }
}
#[inline(always)]
fn neg_r(a: u64, r: u64) -> u64 {
    if a == 0 { 0 } else { r - a }
}
#[inline]
fn modinv_u64(a: u64, m: u64) -> u64 {
    let mut t: i64 = 0;
    let mut newt: i64 = 1;
    let mut r: u64 = m;
    let mut newr: u64 = a % m;
    while newr != 0 {
        let q = r / newr;
        let rem = r - q * newr;
        r = newr;
        newr = rem;
        let tmp_t = t - (q as i64) * newt;
        t = newt;
        newt = tmp_t;
    }
    if t < 0 { (t + m as i64) as u64 } else { t as u64 }
}

#[inline(always)]
fn part_idx(x_raw: u64) -> usize {
    (x_raw.wrapping_mul(0x9e3779b97f4a7c15) >> 56) as usize
}

#[derive(Clone, Copy, Debug)]
struct ArmCfg {
    ring_len: usize,     // 4 or 16
    lag5_16_action: u8,  // 0 = none/wait-for-cap, 1 = respawn, 2 = escape
    use_brent: bool,
    rot_range: usize,    // 255 or 1
    cap_mode: u8,        // 0 = large (40*sqrt(m)*sqrt(1+x)*sqrt(r)), 1 = 40*2^DB since DP
    rand_excl: bool,     // true = J-1 different, false = all J
}

fn arm_config(code: &str) -> ArmCfg {
    match code {
        // (A) baseline S-02722: lag2-4 ring + Brent rotating-offset (range 255), large cap, J-1 diff
        "A"  => ArmCfg { ring_len: 4,  lag5_16_action: 0, use_brent: true,  rot_range: 255, cap_mode: 0, rand_excl: true },
        // (B) lag2..16 ring with escape only on lag<=4 (respawn on lag 5..16), no Brent, large cap
        "B"  => ArmCfg { ring_len: 16, lag5_16_action: 1, use_brent: false, rot_range: 1,   cap_mode: 0, rand_excl: true },
        // (C) A + trail cap 40*2^DB per walker (since last DP)
        "C"  => ArmCfg { ring_len: 4,  lag5_16_action: 0, use_brent: true,  rot_range: 255, cap_mode: 1, rand_excl: true },
        // (D) lag2..16 (escape<=4, wait-for-cap on 5..16), no Brent, cap 40*2^DB (exact S-02699 cap/esc matcher!)
        "D"  => ArmCfg { ring_len: 16, lag5_16_action: 0, use_brent: false, rot_range: 1,   cap_mode: 1, rand_excl: true },
        // (D1) B + C: lag2..16 (escape<=4, respawn 5..16), no Brent, cap 40*2^DB
        "D1" => ArmCfg { ring_len: 16, lag5_16_action: 1, use_brent: false, rot_range: 1,   cap_mode: 1, rand_excl: true },
        // (E) ring4 without Brent override, large cap
        "E"  => ArmCfg { ring_len: 4,  lag5_16_action: 0, use_brent: false, rot_range: 1,   cap_mode: 0, rand_excl: true },
        // (F) A + random escape uniform over all J indices (vs J-1 different)
        "F"  => ArmCfg { ring_len: 4,  lag5_16_action: 0, use_brent: true,  rot_range: 255, cap_mode: 0, rand_excl: false },
        // (G) A + escape offset rotation range 1 (fixed +1 vs rotating 1..255)
        "G"  => ArmCfg { ring_len: 4,  lag5_16_action: 0, use_brent: true,  rot_range: 1,   cap_mode: 0, rand_excl: true },
        _ => panic!("unknown arm {}", code),
    }
}

struct RunResult {
    adds: u64,
    dps: u64,
    escapes: u64,
    brent_hits: u64,
    lag5_16_hits: u64,
    cap_restarts: u64,
    useless_dps: u64,
    k_rec: u64,
    solved: bool,
}

#[inline(always)]
fn fold_point(f: &MontField, r: u64, y_m: u64, a: u64, b: u64) -> (u64, u64, u64) {
    let y_raw = f.from_mont(y_m);
    if y_raw > f.half_p {
        (f.neg(y_m), neg_r(a, r), neg_r(b, r))
    } else {
        (y_m, a, b)
    }
}

fn spawn_walker(c: &Curve, q_m: (u64, u64), rng: &mut SplitMix64) -> (u64, u64, u64, u64, u64) {
    loop {
        let a = 1 + rng.next_mod(c.r - 1);
        let b = 1 + rng.next_mod(c.r - 1);
        let ap = c.mul_aff_m(a, Some((c.px_m, c.py_m)));
        let bq = c.mul_aff_m(b, Some(q_m));
        if let Some((x_m, y_m)) = c.add_aff_m(ap, bq) {
            let (yf_m, af, bf) = fold_point(&c.f, c.r, y_m, a, b);
            let x_raw = c.f.from_mont(x_m);
            return (x_m, yf_m, af, bf, x_raw);
        }
    }
}

#[inline(always)]
fn batch_inv_64(f: &MontField, dx: &[u64; W], inv_dx: &mut [u64; W]) {
    // 4-way independent prefix chains of length 16 to hide Montgomery mul latency
    let mut p0 = [0u64; 16];
    let mut p1 = [0u64; 16];
    let mut p2 = [0u64; 16];
    let mut p3 = [0u64; 16];
    p0[0] = dx[0];
    p1[0] = dx[16];
    p2[0] = dx[32];
    p3[0] = dx[48];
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
    inv_dx[0]  = i0;
    inv_dx[16] = i1;
    inv_dx[32] = i2;
    inv_dx[48] = i3;
}

#[inline(never)]
fn run_instance(
    c: &Curve,
    target_n: u64,
    m_tables: usize,
    db: u32,
    em: u8,
    cfg: ArmCfg,
    seed: u64,
    max_adds: u64,
) -> RunResult {
    let f = c.f;
    let q_m = c.mul_aff_m(target_n, Some((c.px_m, c.py_m))).unwrap();

    let mut tab_rng = SplitMix64::new(seed ^ 0x517cc1b727220a95);
    let mut main_rng = SplitMix64::new(seed);

    let mut jx = vec![0u64; m_tables * J];
    let mut jy = vec![0u64; m_tables * J];
    let mut ja = vec![0u64; m_tables * J];
    let mut jb = vec![0u64; m_tables * J];
    for g in 0..m_tables {
        for k in 0..J {
            loop {
                let a = 1 + tab_rng.next_mod(c.r - 1);
                let b = 1 + tab_rng.next_mod(c.r - 1);
                let ap = c.mul_aff_m(a, Some((c.px_m, c.py_m)));
                let bq = c.mul_aff_m(b, Some(q_m));
                if let Some((xm, ym)) = c.add_aff_m(ap, bq) {
                    let idx = g * J + k;
                    jx[idx] = xm; jy[idx] = ym; ja[idx] = a; jb[idx] = b;
                    break;
                }
            }
        }
    }

    let dp_mask: u64 = (1u64 << db) - 1;
    let x_param = (1u64 << db) as f64 / (2.0 * J as f64);
    let cap_limit: u64 = match cfg.cap_mode {
        0 => (40.0 * (m_tables as f64).sqrt() * (1.0 + x_param).sqrt() * (c.r as f64).sqrt()) as u64,
        1 => 40u64 << db,
        _ => unreachable!(),
    };
    let ring16 = cfg.ring_len == 16;
    let use_brent = cfg.use_brent;

    let mut wx = [0u64; W];
    let mut wy = [0u64; W];
    let mut wa = [0u64; W];
    let mut wb = [0u64; W];
    let mut wx_raw = [0u64; W];

    let mut hist = [[u64::MAX; 16]; W];
    let mut hpos = [0usize; W];
    let mut hlen = [0usize; W];
    let mut pend_esc = [false; W];
    let mut pend_brent = [0usize; W];

    let mut tort_x = [0u64; W];
    let mut b_pow = [2u64; W];
    let mut b_lam = [0u64; W];
    let mut b_cnt = [0u64; W];
    let mut trail_len = [0u64; W];

    macro_rules! reset_w {
        ($w:expr) => {{
            let (xm, ym, a, b, xr) = spawn_walker(c, q_m, &mut main_rng);
            wx[$w] = xm; wy[$w] = ym; wa[$w] = a; wb[$w] = b; wx_raw[$w] = xr;
            hist[$w] = [u64::MAX; 16];
            hist[$w][0] = xr;
            hpos[$w] = 1; hlen[$w] = 1;
            pend_esc[$w] = false; pend_brent[$w] = 0;
            tort_x[$w] = xr; b_pow[$w] = 2; b_lam[$w] = 0; b_cnt[$w] = 0;
            trail_len[$w] = 0;
        }};
    }
    for w in 0..W { reset_w!(w); }

    let mut dp_map: HashMap<u64, (u64, u64)> = HashMap::with_capacity(8192);
    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut escapes: u64 = 0;
    let mut brent_hits: u64 = 0;
    let mut lag5_16_hits: u64 = 0;
    let mut cap_restarts: u64 = 0;
    let mut useless_dps: u64 = 0;

    let mut j_idx = [0usize; W];
    let mut dx = [0u64; W];
    let mut dy = [0u64; W];
    let mut inv_dx = [0u64; W];
    let mut nx = [0u64; W];
    let mut ny = [0u64; W];
    let mut na = [0u64; W];
    let mut nb = [0u64; W];
    let mut nx_raw = [0u64; W];

    while adds < max_adds {
        let mut any_zero = false;
        for w in 0..W {
            let base = part_idx(wx_raw[w]);
            let k = if pend_brent[w] > 0 {
                let off = pend_brent[w];
                pend_brent[w] = 0;
                pend_esc[w] = false;
                escapes += 1;
                (base + off) & (J - 1)
            } else if pend_esc[w] {
                pend_esc[w] = false;
                escapes += 1;
                if em == 1 {
                    if cfg.rand_excl {
                        let r0 = main_rng.next_mod((J - 1) as u64) as usize;
                        if r0 >= base { r0 + 1 } else { r0 }
                    } else {
                        main_rng.next_mod(J as u64) as usize
                    }
                } else {
                    (base + 1) & (J - 1)
                }
            } else {
                base
            };
            let flat = (w % m_tables) * J + k;
            j_idx[w] = flat;
            let d = f.sub(jx[flat], wx[w]);
            dx[w] = d;
            dy[w] = f.sub(jy[flat], wy[w]);
            if d == 0 { any_zero = true; }
        }

        if !any_zero {
            batch_inv_64(&f, &dx, &mut inv_dx);
            // Tight pure-arithmetic loop for all 64 walkers (maximum ILP!)
            for w in 0..W {
                let flat = j_idx[w];
                let lam = f.mul(dy[w], inv_dx[w]);
                let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[flat]);
                let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                let a3 = add_r(wa[w], ja[flat], c.r);
                let b3 = add_r(wb[w], jb[flat], c.r);
                let (yf, af, bf) = fold_point(&f, c.r, y3, a3, b3);
                nx[w] = x3; ny[w] = yf; na[w] = af; nb[w] = bf;
                nx_raw[w] = f.from_mont(x3);
            }
        } else {
            let mut dx_safe = dx;
            for w in 0..W { if dx_safe[w] == 0 { dx_safe[w] = f.r1; } }
            batch_inv_64(&f, &dx_safe, &mut inv_dx);
            for w in 0..W {
                let flat = j_idx[w];
                let (x3, y3, a3, b3) = if dx[w] != 0 {
                    let lam = f.mul(dy[w], inv_dx[w]);
                    let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[flat]);
                    let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                    (x3, y3, add_r(wa[w], ja[flat], c.r), add_r(wb[w], jb[flat], c.r))
                } else if let Some((xm, ym)) = c.add_aff_m(Some((wx[w], wy[w])), Some((jx[flat], jy[flat]))) {
                    (xm, ym, add_r(wa[w], ja[flat], c.r), add_r(wb[w], jb[flat], c.r))
                } else {
                    nx_raw[w] = u64::MAX; // sentinel for infinity respawn
                    continue;
                };
                let (yf, af, bf) = fold_point(&f, c.r, y3, a3, b3);
                nx[w] = x3; ny[w] = yf; na[w] = af; nb[w] = bf;
                nx_raw[w] = f.from_mont(x3);
            }
        }

        for w in 0..W {
            adds += 1;
            let xr = nx_raw[w];
            if xr == u64::MAX {
                reset_w!(w);
                continue;
            }
            wx[w] = nx[w]; wy[w] = ny[w]; wa[w] = na[w]; wb[w] = nb[w]; wx_raw[w] = xr;
            trail_len[w] += 1;

            if (xr & dp_mask) == 0 {
                dps += 1;
                if cfg.cap_mode == 1 { trail_len[w] = 0; }
                let af = wa[w]; let bf = wb[w];
                if let Some(&(a0, b0)) = dp_map.get(&xr) {
                    if b0 != bf {
                        let num = sub_r(af, a0, c.r);
                        let den = sub_r(b0, bf, c.r);
                        let k_rec = ((num as u128 * modinv_u64(den, c.r) as u128) % c.r as u128) as u64;
                        return RunResult {
                            adds, dps, escapes, brent_hits, lag5_16_hits, cap_restarts, useless_dps,
                            k_rec, solved: true,
                        };
                    } else {
                        useless_dps += 1;
                    }
                } else {
                    dp_map.insert(xr, (af, bf));
                }
            }

            if trail_len[w] >= cap_limit {
                cap_restarts += 1;
                reset_w!(w);
                continue;
            }

            let hp = hpos[w];
            let hl = hlen[w];
            let mut matched_lag = 0usize;
            if !ring16 {
                let h = &hist[w];
                if hl >= 2 && h[(hp + 14) & 15] == xr {
                    matched_lag = 2;
                } else if hl >= 3 && h[(hp + 13) & 15] == xr {
                    matched_lag = 3;
                } else if hl >= 4 && h[(hp + 12) & 15] == xr {
                    matched_lag = 4;
                }
            } else {
                let h = &hist[w];
                let mut any_hit = false;
                for i in 0..16 { any_hit |= h[i] == xr; }
                if any_hit {
                    let avail = hl.min(16);
                    for lag in 2..=avail {
                        if h[(hp + 16 - lag) & 15] == xr {
                            matched_lag = lag;
                            break;
                        }
                    }
                }
            }
            hist[w][hp] = xr;
            hpos[w] = (hp + 1) & 15;
            if hl < 16 { hlen[w] = hl + 1; }

            if matched_lag > 0 {
                if matched_lag <= 4 {
                    pend_esc[w] = true;
                } else {
                    lag5_16_hits += 1;
                    if cfg.lag5_16_action == 1 {
                        reset_w!(w);
                        continue;
                    } else if cfg.lag5_16_action == 2 {
                        pend_esc[w] = true;
                    }
                }
            }

            if use_brent {
                b_lam[w] += 1;
                if xr == tort_x[w] {
                    brent_hits += 1;
                    b_cnt[w] += 1;
                    let off = if cfg.rot_range <= 1 {
                        1
                    } else {
                        1 + (b_cnt[w] as usize % cfg.rot_range)
                    };
                    pend_brent[w] = off;
                    tort_x[w] = xr;
                    b_pow[w] = 2;
                    b_lam[w] = 0;
                } else if b_lam[w] == b_pow[w] {
                    tort_x[w] = xr;
                    b_pow[w] <<= 1;
                    b_lam[w] = 0;
                }
            }
        }
    }

    RunResult {
        adds, dps, escapes, brent_hits, lag5_16_hits, cap_restarts, useless_dps,
        k_rec: 0, solved: false,
    }
}

#[derive(Clone)]
struct Job {
    curve_idx: usize,
    target_idx: usize,
    target_n: u64,
    arm: String,
    db: u32,
    em: u8,
    m_tables: usize,
    seed: u64,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: negwalk_t2201 <curves_tsv> <jobs_tsv> <out_tsv> [threads] [max_adds]");
        std::process::exit(1);
    }
    let curves_path = &args[1];
    let jobs_path = &args[2];
    let out_path = &args[3];
    let n_threads: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(20);
    let max_adds: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(8_000_000_000);

    let mut curves: Vec<Curve> = Vec::new();
    {
        let f = BufReader::new(File::open(curves_path).unwrap());
        for line in f.lines() {
            let l = line.unwrap();
            if l.is_empty() || l.starts_with('#') { continue; }
            let parts: Vec<&str> = l.split('\t').collect();
            let set_id: usize = parts[1].parse().unwrap();
            let p: u64 = parts[2].parse().unwrap();
            let a: u64 = parts[3].parse().unwrap();
            let r: u64 = parts[5].parse().unwrap();
            let px: u64 = parts[6].parse().unwrap();
            let py: u64 = parts[7].parse().unwrap();
            curves.push(Curve::new(set_id, p, a, r, px, py));
        }
    }

    let mut jobs: Vec<Job> = Vec::new();
    {
        let f = BufReader::new(File::open(jobs_path).unwrap());
        for line in f.lines() {
            let l = line.unwrap();
            if l.is_empty() || l.starts_with('#') { continue; }
            let parts: Vec<&str> = l.split('\t').collect();
            jobs.push(Job {
                curve_idx: parts[0].parse().unwrap(),
                target_idx: parts[1].parse().unwrap(),
                target_n: parts[2].parse().unwrap(),
                arm: parts[3].to_string(),
                db: parts[4].parse().unwrap(),
                em: parts[5].parse().unwrap(),
                m_tables: parts[6].parse().unwrap(),
                seed: parts[7].parse().unwrap(),
            });
        }
    }

    let curves = Arc::new(curves);
    let jobs = Arc::new(jobs);
    let next_idx = Arc::new(Mutex::new(0usize));
    let results: Arc<Mutex<Vec<(usize, String)>>> = Arc::new(Mutex::new(Vec::with_capacity(jobs.len())));

    let mut handles = Vec::new();
    for _ in 0..n_threads {
        let curves = Arc::clone(&curves);
        let jobs = Arc::clone(&jobs);
        let next_idx = Arc::clone(&next_idx);
        let results = Arc::clone(&results);
        handles.push(thread::spawn(move || {
            loop {
                let ji = {
                    let mut g = next_idx.lock().unwrap();
                    if *g >= jobs.len() { break; }
                    let cur = *g;
                    *g += 1;
                    cur
                };
                let job = &jobs[ji];
                let c = &curves[job.curve_idx];
                let cfg = arm_config(&job.arm);
                let res = run_instance(c, job.target_n, job.m_tables, job.db, job.em, cfg, job.seed, max_adds);
                let line = format!(
                    "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                    job.curve_idx, c.set_id, job.target_idx, job.arm, job.db, job.em, job.m_tables,
                    res.adds, res.dps, res.escapes, res.brent_hits, res.lag5_16_hits,
                    res.cap_restarts, res.useless_dps, if res.solved { res.k_rec } else { 0 }
                );
                results.lock().unwrap().push((ji, line));
            }
        }));
    }
    for h in handles { h.join().unwrap(); }

    let mut res = results.lock().unwrap();
    res.sort_by_key(|x| x.0);
    let mut out = BufWriter::new(File::create(out_path).unwrap());
    writeln!(out, "#curve_idx\tset_id\ttarget_idx\tarm\tdb\tem\tm\tadds\tdps\tescapes\tbrent_hits\tlag5_16_hits\tcap_restarts\tuseless_dps\tk_rec").unwrap();
    for (_, line) in res.iter() {
        out.write_all(line.as_bytes()).unwrap();
    }
}
