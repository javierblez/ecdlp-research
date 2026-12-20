// T-2359: Single-core pinned G6 class-walk timing engine over 40/44/48/56-bit j=0 pseudo-Mersenne curves.
// Key engineering properties:
//   - Standard-residue G6 canonicalization: min(x, beta*x, beta^2*x) in [0, p-1], y even (NO Montgomery x bug!).
//   - W = 16 walkers with 4-way ILP batch inversion (matching T-1660 / T-1856).
//   - J = 256 jump table, lag-2/3/4 escape: mode 0 = det (base+1)&255, mode 1 = rand (base+1..255)&255.
//   - Full-Markov-state lag-6/8 zero-FP cycle safety in det mode (so no walker stalls at high DB).
//   - Pre-sized DP hash table sized to realistic working set next_pow2(max(256, ceil(4 * E_entries(bits, DB))))
//     allocated and zeroed BEFORE starting the walk timer (no setup/memset contamination!).
//     Auto-grows at 65% load if a tail run exceeds expected size; exact peak table_bytes reported per solve.
//   - Records exact walk-only CLOCK_MONOTONIC wall_ns and CLOCK_THREAD_CPUTIME_ID cpu_ns per solve
//     (giving exact cpu_over_wall per instance) plus batched rdtsc dp_share.
// Compiles cleanly with zero external crates: rustc -O -C target-cpu=native t2359_engine.rs -o t2359_engine

use std::arch::x86_64::_rdtsc;
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};

const W: usize = 16;
const J: usize = 256;

#[repr(C)]
struct Timespec {
    tv_sec: i64,
    tv_nsec: i64,
}

const CLOCK_MONOTONIC: i32 = 1;
const CLOCK_THREAD_CPUTIME_ID: i32 = 3;

unsafe extern "C" {
    fn clock_gettime(clk_id: i32, tp: *mut Timespec) -> i32;
}

#[inline(always)]
fn now_ns(clk: i32) -> u64 {
    let mut ts = Timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { clock_gettime(clk, &mut ts) };
    (ts.tv_sec as u64) * 1_000_000_000 + (ts.tv_nsec as u64)
}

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
    ((z ^ (z >> 31)) & 255) as usize
}

#[inline(always)]
fn hash_dp(x: u64) -> usize {
    let mut z = (x ^ 0x517cc1b727220a95).wrapping_mul(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    (z ^ (z >> 31)) as usize
}

#[derive(Clone, Copy)]
struct PmField<const BITS: u32> {
    p: u64,
    c: u64,
}

impl<const BITS: u32> PmField<BITS> {
    const MASK: u64 = (1u64 << BITS) - 1;

    fn new(p: u64) -> Self {
        let c = (1u64 << BITS) - p;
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
        let lo = (prod as u64) & Self::MASK;
        let hi = (prod >> BITS) as u64;
        let t = (lo as u128) + (hi as u128) * (self.c as u128);
        let t_lo = (t as u64) & Self::MASK;
        let t_hi = (t >> BITS) as u64;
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
        let top_shift = ((BITS - 1) / 4) * 4;
        let mut acc = tbl[((exp >> top_shift) & 0xF) as usize];
        let mut shift = (top_shift as i32) - 4;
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
fn mul_r(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}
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
struct CurveMeta {
    bits: u32,
    p: u64,
    r: u64,
    beta: u64,
    beta2: u64,
    lam: u64,
    lam2: u64,
    px: u64,
    py: u64,
}

#[inline(always)]
fn add_aff<const BITS: u32>(f: &PmField<BITS>, p1: Option<(u64, u64)>, p2: Option<(u64, u64)>) -> Option<(u64, u64)> {
    match (p1, p2) {
        (None, q) => q,
        (p, None) => p,
        (Some((x1, y1)), Some((x2, y2))) => {
            if x1 == x2 {
                if f.add(y1, y2) == 0 { return None; }
                let x1_2 = f.mul(x1, x1);
                let num = f.add(f.add(x1_2, x1_2), x1_2);
                let lam = f.mul(num, f.inv(f.add(y1, y1)));
                let x3 = f.sub(f.sub(f.mul(lam, lam), x1), x2);
                Some((x3, f.sub(f.mul(lam, f.sub(x1, x3)), y1)))
            } else {
                let lam = f.mul(f.sub(y2, y1), f.inv(f.sub(x2, x1)));
                let x3 = f.sub(f.sub(f.mul(lam, lam), x1), x2);
                Some((x3, f.sub(f.mul(lam, f.sub(x1, x3)), y1)))
            }
        }
    }
}

fn mul_aff<const BITS: u32>(f: &PmField<BITS>, mut k: u64, mut base: Option<(u64, u64)>) -> Option<(u64, u64)> {
    let mut acc = None;
    while k > 0 {
        if (k & 1) != 0 { acc = add_aff(f, acc, base); }
        base = add_aff(f, base, base);
        k >>= 1;
    }
    acc
}

#[inline(always)]
fn canon_g6<const BITS: u32>(
    f: &PmField<BITS>,
    cm: &CurveMeta,
    x: u64,
    y: u64,
    a: u64,
    b: u64,
) -> (u64, u64, u64, u64) {
    let x1 = f.mul(x, cm.beta);
    let x2 = f.mul(x, cm.beta2);
    let (xc, mut ac, mut bc) = if x <= x1 && x <= x2 {
        (x, a, b)
    } else if x1 <= x2 {
        (x1, mul_r(a, cm.lam, cm.r), mul_r(b, cm.lam, cm.r))
    } else {
        (x2, mul_r(a, cm.lam2, cm.r), mul_r(b, cm.lam2, cm.r))
    };
    let yc = if (y & 1) != 0 {
        ac = if ac == 0 { 0 } else { cm.r - ac };
        bc = if bc == 0 { 0 } else { cm.r - bc };
        if y == 0 { 0 } else { f.p - y }
    } else {
        y
    };
    (xc, yc, ac, bc)
}

#[inline(always)]
fn batch_inv_16<const BITS: u32>(f: &PmField<BITS>, dx: &[u64; W], inv_dx: &mut [u64; W]) {
    let mut p0 = [0u64; 4];
    let mut p1 = [0u64; 4];
    let mut p2 = [0u64; 4];
    let mut p3 = [0u64; 4];
    p0[0] = dx[0]; p1[0] = dx[4]; p2[0] = dx[8]; p3[0] = dx[12];
    for i in 1..4 {
        p0[i] = f.mul(p0[i - 1], dx[i]);
        p1[i] = f.mul(p1[i - 1], dx[4 + i]);
        p2[i] = f.mul(p2[i - 1], dx[8 + i]);
        p3[i] = f.mul(p3[i - 1], dx[12 + i]);
    }
    let q01 = f.mul(p0[3], p1[3]);
    let q23 = f.mul(p2[3], p3[3]);
    let tot = f.mul(q01, q23);
    let inv_tot = f.inv(tot);
    let inv_01 = f.mul(inv_tot, q23);
    let inv_23 = f.mul(inv_tot, q01);
    let mut i0 = f.mul(inv_01, p1[3]);
    let mut i1 = f.mul(inv_01, p0[3]);
    let mut i2 = f.mul(inv_23, p3[3]);
    let mut i3 = f.mul(inv_23, p2[3]);
    for i in (1..4).rev() {
        inv_dx[i]      = f.mul(i0, p0[i - 1]); i0 = f.mul(i0, dx[i]);
        inv_dx[4 + i]  = f.mul(i1, p1[i - 1]); i1 = f.mul(i1, dx[4 + i]);
        inv_dx[8 + i]  = f.mul(i2, p2[i - 1]); i2 = f.mul(i2, dx[8 + i]);
        inv_dx[12 + i] = f.mul(i3, p3[i - 1]); i3 = f.mul(i3, dx[12 + i]);
    }
    inv_dx[0] = i0; inv_dx[4] = i1; inv_dx[8] = i2; inv_dx[12] = i3;
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct DpSlot {
    key: u64, // x + 1 (0 = empty)
    a: u64,
    b: u64,
}

struct DpTable {
    slots: Vec<DpSlot>,
    mask: usize,
    count: usize,
    grows: u32,
}

impl DpTable {
    fn with_slots(n_slots: usize) -> Self {
        let cap = n_slots.next_power_of_two().max(256);
        Self {
            slots: vec![DpSlot::default(); cap],
            mask: cap - 1,
            count: 0,
            grows: 0,
        }
    }
    fn bytes(&self) -> usize {
        self.slots.len() * std::mem::size_of::<DpSlot>()
    }
    #[cold]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let mut ns = vec![DpSlot::default(); new_cap];
        for s in &self.slots {
            if s.key != 0 {
                let mut h = hash_dp(s.key - 1) & new_mask;
                while ns[h].key != 0 { h = (h + 1) & new_mask; }
                ns[h] = *s;
            }
        }
        self.slots = ns;
        self.mask = new_mask;
        self.grows += 1;
    }
    #[inline(always)]
    fn probe_or_insert(&mut self, x: u64, a: u64, b: u64) -> Option<(u64, u64)> {
        if self.count * 10 >= self.slots.len() * 6 {
            self.grow();
        }
        let target = x + 1;
        let mut h = hash_dp(x) & self.mask;
        loop {
            let s = unsafe { *self.slots.get_unchecked(h) };
            if s.key == 0 {
                unsafe { *self.slots.get_unchecked_mut(h) = DpSlot { key: target, a, b }; }
                self.count += 1;
                return None;
            }
            if s.key == target {
                return Some((s.a, s.b));
            }
            h = (h + 1) & self.mask;
        }
    }
}

struct SolveOut {
    adds: u64,
    dps: u64,
    entries: u64,
    table_bytes: usize,
    grows: u32,
    escapes: u64,
    respawns: u64,
    wall_ns: u64,
    cpu_ns: u64,
    dp_cycles: u64,
    tot_cycles: u64,
    k_rec: u64,
    solved: bool,
    trace_xor: u64,
}

fn initial_table_slots(bits: u32, db: u32, rand_mode: bool) -> usize {
    // Expected G6 entries ~ 0.512 * 2^(bits/2 - db) for det; slightly larger for rand at high DB
    let half = (bits as f64) * 0.5;
    let mut e_adds = 0.512 * 2.0f64.powf(half);
    if rand_mode {
        let x = 2.0f64.powi(db as i32) / (6.0 * (J as f64));
        e_adds *= (1.0 + x).sqrt();
    }
    let e_entries = e_adds / 2.0f64.powi(db as i32);
    // Target ~25-40% average load factor: slots = next_pow2(max(256, ceil(3.5 * e_entries)))
    let want = (3.5 * e_entries).ceil() as usize;
    want.max(256).next_power_of_two()
}

fn spawn_g6<const BITS: u32>(
    f: &PmField<BITS>,
    cm: &CurveMeta,
    q: (u64, u64),
    rng: &mut SplitMix64,
) -> (u64, u64, u64, u64) {
    loop {
        let a = 1 + rng.next_mod(cm.r - 1);
        let b = 1 + rng.next_mod(cm.r - 1);
        if let Some((x, y)) = add_aff(f, mul_aff(f, a, Some((cm.px, cm.py))), mul_aff(f, b, Some(q))) {
            return canon_g6(f, cm, x, y, a, b);
        }
    }
}

#[inline(never)]
fn run_solve<const BITS: u32, const RAND_ESC: bool>(
    cm: &CurveMeta,
    target_n: u64,
    db: u32,
    seed: u64,
    max_adds: u64,
    trace_steps: u64,
    override_slots: usize,
) -> SolveOut {
    let f = PmField::<BITS>::new(cm.p);
    let q = mul_aff(&f, target_n, Some((cm.px, cm.py))).unwrap();

    // Setup BEFORE starting walk timer!
    let mut tab_rng = SplitMix64::new(seed ^ 0x517cc1b727220a95);
    let mut start_rng = SplitMix64::new(seed ^ 0xa5a5a5a55a5a5a5a);
    let mut esc_rng = SplitMix64::new(seed ^ 0x123456789abcdef0);

    let mut jx = [0u64; J];
    let mut jy = [0u64; J];
    let mut ja = [0u64; J];
    let mut jb = [0u64; J];
    for k in 0..J {
        loop {
            let a = 1 + tab_rng.next_mod(cm.r - 1);
            let b = 1 + tab_rng.next_mod(cm.r - 1);
            if let Some((x, y)) = add_aff(&f, mul_aff(&f, a, Some((cm.px, cm.py))), mul_aff(&f, b, Some(q))) {
                jx[k] = x; jy[k] = y; ja[k] = a; jb[k] = b;
                break;
            }
        }
    }

    let mut wx = [0u64; W];
    let mut wy = [0u64; W];
    let mut wa = [0u64; W];
    let mut wb = [0u64; W];
    // 12-slot x ring + 12-bit pend_esc history for exact zero-FP Markov lag-6/8 cycle safety in det mode
    let mut hist = [[u64::MAX; 12]; W];
    let mut pe_bits = [0u16; W];
    let mut pend_esc = [false; W];
    let mut since_dp = [0u64; W];

    for w in 0..W {
        let (x, y, a, b) = spawn_g6(&f, cm, q, &mut start_rng);
        wx[w] = x; wy[w] = y; wa[w] = a; wb[w] = b;
        hist[w][0] = x;
    }

    let init_slots = if override_slots > 0 { override_slots } else { initial_table_slots(BITS, db, RAND_ESC) };
    let mut dp = DpTable::with_slots(init_slots);
    // Touch pages so page-fault allocation isn't billed to first probe
    for i in (0..dp.slots.len()).step_by(170) {
        dp.slots[i].key = 0;
    }

    let dp_mask: u64 = if db == 0 { 0 } else { (1u64 << db) - 1 };
    let cap_limit: u64 = (40u64 << db).max(65536);

    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut escapes: u64 = 0;
    let mut respawns: u64 = 0;
    let mut dp_cycles: u64 = 0;
    let mut trace_xor: u64 = 0;

    let mut j_idx = [0usize; W];
    let mut dx = [0u64; W];
    let mut dy = [0u64; W];
    let mut inv_dx = [0u64; W];
    let mut nx = [0u64; W];
    let mut ny = [0u64; W];
    let mut na = [0u64; W];
    let mut nb = [0u64; W];

    let step_limit = if trace_steps > 0 { trace_steps } else { max_adds };

    // === START WALK-ONLY TIMER ===
    let t_wall0 = now_ns(CLOCK_MONOTONIC);
    let t_cpu0 = now_ns(CLOCK_THREAD_CPUTIME_ID);
    let tsc0 = unsafe { _rdtsc() };

    while adds < step_limit {
        let mut any_zero = false;
        for w in 0..W {
            let base = part_idx(wx[w]);
            let k = if pend_esc[w] {
                pend_esc[w] = false;
                escapes += 1;
                if RAND_ESC {
                    let delta = 1 + (esc_rng.next_u64() % ((J - 1) as u64)) as usize;
                    (base + delta) & (J - 1)
                } else {
                    (base + 1) & (J - 1)
                }
            } else {
                base
            };
            j_idx[w] = k;
            let d = f.sub(jx[k], wx[w]);
            dx[w] = d;
            dy[w] = f.sub(jy[k], wy[w]);
            if d == 0 { any_zero = true; }
        }

        if !any_zero {
            batch_inv_16(&f, &dx, &mut inv_dx);
            for w in 0..W {
                let k = j_idx[w];
                let lam = f.mul(dy[w], inv_dx[w]);
                let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[k]);
                let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                let a3 = add_r(wa[w], ja[k], cm.r);
                let b3 = add_r(wb[w], jb[k], cm.r);
                let (xc, yc, ac, bc) = canon_g6(&f, cm, x3, y3, a3, b3);
                nx[w] = xc; ny[w] = yc; na[w] = ac; nb[w] = bc;
            }
        } else {
            let mut dx_safe = dx;
            for w in 0..W { if dx_safe[w] == 0 { dx_safe[w] = 1; } }
            batch_inv_16(&f, &dx_safe, &mut inv_dx);
            for w in 0..W {
                let k = j_idx[w];
                let (x3, y3, a3, b3) = if dx[w] != 0 {
                    let lam = f.mul(dy[w], inv_dx[w]);
                    let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[k]);
                    let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                    (x3, y3, add_r(wa[w], ja[k], cm.r), add_r(wb[w], jb[k], cm.r))
                } else if let Some((x, y)) = add_aff(&f, Some((wx[w], wy[w])), Some((jx[k], jy[k]))) {
                    (x, y, add_r(wa[w], ja[k], cm.r), add_r(wb[w], jb[k], cm.r))
                } else {
                    nx[w] = u64::MAX;
                    continue;
                };
                let (xc, yc, ac, bc) = canon_g6(&f, cm, x3, y3, a3, b3);
                nx[w] = xc; ny[w] = yc; na[w] = ac; nb[w] = bc;
            }
        }

        let mut dp_mask_batch: u16 = 0;
        for w in 0..W {
            let xr = nx[w];
            if xr != u64::MAX && (xr & dp_mask) == 0 {
                dp_mask_batch |= 1u16 << w;
            }
        }

        // Batched rdtsc timing of DP-handling block only when at least 1 DP occurs in this 16-walker batch
        if dp_mask_batch != 0 {
            let dt0 = unsafe { _rdtsc() };
            let mut m = dp_mask_batch;
            while m != 0 {
                let w = m.trailing_zeros() as usize;
                m &= m - 1;
                let xr = nx[w];
                let ac = na[w];
                let bc = nb[w];
                dps += 1;
                since_dp[w] = 0;
                if let Some((a0, b0)) = dp.probe_or_insert(xr, ac, bc) {
                    if b0 != bc && trace_steps == 0 {
                        let dt1 = unsafe { _rdtsc() };
                        dp_cycles += dt1.wrapping_sub(dt0);
                        let tsc1 = dt1;
                        let t_cpu1 = now_ns(CLOCK_THREAD_CPUTIME_ID);
                        let t_wall1 = now_ns(CLOCK_MONOTONIC);
                        let num = sub_r(ac, a0, cm.r);
                        let den = sub_r(b0, bc, cm.r);
                        let k_rec = mul_r(num, modinv_u64(den, cm.r), cm.r);
                        return SolveOut {
                            adds: adds + (w as u64) + 1,
                            dps,
                            entries: dp.count as u64,
                            table_bytes: dp.bytes(),
                            grows: dp.grows,
                            escapes,
                            respawns,
                            wall_ns: t_wall1 - t_wall0,
                            cpu_ns: t_cpu1 - t_cpu0,
                            dp_cycles,
                            tot_cycles: tsc1.wrapping_sub(tsc0),
                            k_rec,
                            solved: true,
                            trace_xor,
                        };
                    }
                }
            }
            dp_cycles += unsafe { _rdtsc() }.wrapping_sub(dt0);
        }

        for w in 0..W {
            adds += 1;
            let xr = nx[w];
            if trace_steps > 0 {
                trace_xor = trace_xor.rotate_left(7) ^ xr ^ (adds << 1);
            }
            if xr == u64::MAX {
                let (x, y, a, b) = spawn_g6(&f, cm, q, &mut esc_rng);
                wx[w] = x; wy[w] = y; wa[w] = a; wb[w] = b;
                hist[w] = [u64::MAX; 12]; hist[w][0] = x; pe_bits[w] = 0; pend_esc[w] = false; since_dp[w] = 0;
                respawns += 1;
                continue;
            }
            wx[w] = xr; wy[w] = ny[w]; wa[w] = na[w]; wb[w] = nb[w];
            if (dp_mask_batch & (1u16 << w)) == 0 {
                since_dp[w] += 1;
            }
            if since_dp[w] >= cap_limit {
                let (x, y, a, b) = spawn_g6(&f, cm, q, &mut esc_rng);
                wx[w] = x; wy[w] = y; wa[w] = a; wb[w] = b;
                hist[w] = [u64::MAX; 12]; hist[w][0] = x; pe_bits[w] = 0; pend_esc[w] = false; since_dp[w] = 0;
                respawns += 1;
                continue;
            }
            let h = &mut hist[w];
            let hit24 = (xr == h[1]) | (xr == h[2]) | (xr == h[3]);
            // Exact zero-FP full-Markov-state lag-6/8 cycle safety in det mode
            if !RAND_ESC {
                let pe_now = hit24 as u16;
                let cyc6 = (xr == h[5]) & (h[0] == h[6]) & (h[1] == h[7]) & (h[2] == h[8]) & (pe_now == ((pe_bits[w] >> 5) & 1));
                let cyc8 = (xr == h[7]) & (h[0] == h[8]) & (h[1] == h[9]) & (h[2] == h[10]) & (pe_now == ((pe_bits[w] >> 7) & 1));
                if cyc6 | cyc8 {
                    let (x, y, a, b) = spawn_g6(&f, cm, q, &mut esc_rng);
                    wx[w] = x; wy[w] = y; wa[w] = a; wb[w] = b;
                    *h = [u64::MAX; 12]; h[0] = x; pe_bits[w] = 0; pend_esc[w] = false; since_dp[w] = 0;
                    respawns += 1;
                    continue;
                }
                pe_bits[w] = (pe_bits[w] << 1) | pe_now;
                h[11] = h[10]; h[10] = h[9]; h[9] = h[8]; h[8] = h[7];
                h[7] = h[6]; h[6] = h[5]; h[5] = h[4]; h[4] = h[3];
            }
            h[3] = h[2]; h[2] = h[1]; h[1] = h[0]; h[0] = xr;
            if hit24 { pend_esc[w] = true; }
        }
    }

    let tsc1 = unsafe { _rdtsc() };
    let t_cpu1 = now_ns(CLOCK_THREAD_CPUTIME_ID);
    let t_wall1 = now_ns(CLOCK_MONOTONIC);
    SolveOut {
        adds,
        dps,
        entries: dp.count as u64,
        table_bytes: dp.bytes(),
        grows: dp.grows,
        escapes,
        respawns,
        wall_ns: t_wall1 - t_wall0,
        cpu_ns: t_cpu1 - t_cpu0,
        dp_cycles,
        tot_cycles: tsc1.wrapping_sub(tsc0),
        k_rec: 0,
        solved: false,
        trace_xor,
    }
}

fn dispatch(cm: &CurveMeta, target_n: u64, db: u32, rand_esc: bool, seed: u64, max_adds: u64, trace_steps: u64, override_slots: usize) -> SolveOut {
    match (cm.bits, rand_esc) {
        (40, false) => run_solve::<40, false>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (40, true)  => run_solve::<40, true>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (44, false) => run_solve::<44, false>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (44, true)  => run_solve::<44, true>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (48, false) => run_solve::<48, false>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (48, true)  => run_solve::<48, true>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (56, false) => run_solve::<56, false>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        (56, true)  => run_solve::<56, true>(cm, target_n, db, seed, max_adds, trace_steps, override_slots),
        _ => panic!("Unsupported bits={}", cm.bits),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: t2359_engine <curves.tsv> <jobs.tsv> <out.tsv> [warmup_ms]");
        std::process::exit(1);
    }
    let mut curves: HashMap<(u32, usize), CurveMeta> = HashMap::new();
    for line in BufReader::new(File::open(&args[1]).unwrap()).lines() {
        let l = line.unwrap();
        if l.is_empty() || l.starts_with('#') { continue; }
        let p: Vec<&str> = l.split('\t').collect();
        let bits: u32 = p[0].parse().unwrap();
        let ci: usize = p[1].parse().unwrap();
        let prime: u64 = p[2].parse().unwrap();
        let r: u64 = p[4].parse().unwrap();
        let beta: u64 = p[5].parse().unwrap();
        let lam: u64 = p[6].parse().unwrap();
        let beta2 = (((beta as u128) * (beta as u128)) % (prime as u128)) as u64;
        let lam2 = (r - 1 - lam) % r;
        curves.insert((bits, ci), CurveMeta {
            bits, p: prime, r, beta, beta2, lam, lam2,
            px: p[7].parse().unwrap(),
            py: p[8].parse().unwrap(),
        });
    }

    // Optional CPU frequency warmup (default 250 ms)
    let warmup_ms: u64 = if args.len() > 4 { args[4].parse().unwrap_or(250) } else { 250 };
    if warmup_ms > 0 {
        let t0 = now_ns(CLOCK_MONOTONIC);
        let mut x = 1u64;
        while now_ns(CLOCK_MONOTONIC) - t0 < warmup_ms * 1_000_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        }
        std::hint::black_box(x);
    }

    let mut out = BufWriter::new(File::create(&args[3]).unwrap());
    writeln!(
        out,
        "tag\tbits\tcurve\ttarget\tdb\tesc\trep\tadds\tdps\tentries\ttable_bytes\tgrows\tescapes\trespawns\twall_ns\tcpu_ns\tdp_cycles\ttot_cycles\tk_rec\tsolved\ttrace_xor"
    ).unwrap();

    // Job format: tag bits curve target k_true seed db esc(0=det,1=rand) rep max_adds trace_steps override_slots
    let mut n_jobs = 0usize;
    let mut tot_adds = 0u64;
    let mut tot_wall = 0u64;
    for line in BufReader::new(File::open(&args[2]).unwrap()).lines() {
        let l = line.unwrap();
        if l.is_empty() || l.starts_with('#') { continue; }
        let p: Vec<&str> = l.split('\t').collect();
        let tag = p[0];
        let bits: u32 = p[1].parse().unwrap();
        let ci: usize = p[2].parse().unwrap();
        let ti: usize = p[3].parse().unwrap();
        let k_true: u64 = p[4].parse().unwrap();
        let seed: u64 = p[5].parse().unwrap();
        let db: u32 = p[6].parse().unwrap();
        let esc: u8 = p[7].parse().unwrap();
        let rep: u32 = p[8].parse().unwrap();
        let max_adds: u64 = p[9].parse().unwrap();
        let trace_steps: u64 = if p.len() > 10 { p[10].parse().unwrap() } else { 0 };
        let override_slots: usize = if p.len() > 11 { p[11].parse().unwrap() } else { 0 };

        let cm = curves.get(&(bits, ci)).expect("missing curve");
        let res = dispatch(cm, k_true, db, esc != 0, seed, max_adds, trace_steps, override_slots);
        if trace_steps == 0 {
            assert!(res.solved && res.k_rec == k_true, "Solve failed or wrong k at {} bits={} c={} t={} db={} esc={}", tag, bits, ci, ti, db, esc);
        }
        writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            tag, bits, ci, ti, db, esc, rep,
            res.adds, res.dps, res.entries, res.table_bytes, res.grows, res.escapes, res.respawns,
            res.wall_ns, res.cpu_ns, res.dp_cycles, res.tot_cycles, res.k_rec,
            if res.solved { 1 } else { 0 }, res.trace_xor
        ).unwrap();
        n_jobs += 1;
        tot_adds += res.adds;
        tot_wall += res.wall_ns;
    }
    out.flush().unwrap();
    eprintln!(
        "Done {} jobs, {:.3}B adds in {:.2}s walk-wall ({:.2} M adds/s single-core)",
        n_jobs,
        tot_adds as f64 / 1e9,
        tot_wall as f64 / 1e9,
        tot_adds as f64 / (tot_wall as f64 / 1e3)
    );
}
