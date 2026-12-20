// T-2145: Clean-room multi-threaded 44-bit A=2 negation-map DP Pollard-rho engine.
// General prime-order curves E/F_p: y^2 = x^3 + a*x + b (p < 2^62), 64-bit Montgomery arithmetic,
// W=64 lockstep walkers with tree Montgomery batch inversion, J=256 jumps per table,
// m independent jump tables (walker w uses group w % m), group-major jump RNG,
// lags 2..4 escape (det: (i0+1)&255; rand: uniform != i0), lags 5..16 cycle respawn,
// trail cap 40 * 2^DB per walker, DP-continuing shared open-addressed DP table.
// Zero external crates: rustc -O -C target-cpu=native t2145_engine.rs -o t2145_engine

use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const W: usize = 64;
const J: usize = 256;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);
impl SplitMix64 {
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
    fn next_mod(&mut self, m: u64) -> u64 { self.next_u64() % m }
}

#[derive(Clone, Copy)]
struct MontField {
    p: u64,
    half: u64,
    n0_inv: u64, // -p^{-1} mod 2^64
    r1: u64,     // 2^64 mod p
    r2: u64,     // 2^128 mod p
    a_m: u64,    // curve coefficient a in Montgomery form
}

impl MontField {
    fn new(p: u64, a_coeff: u64) -> Self {
        // Compute p^{-1} mod 2^64 via Newton-Raphson
        let mut inv: u64 = 1;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv)));
        }
        let n0_inv = inv.wrapping_neg();
        let r1 = (((1u128) << 64) % (p as u128)) as u64;
        let r2 = (((r1 as u128) * (r1 as u128)) % (p as u128)) as u64;
        let mut f = Self { p, half: (p - 1) >> 1, n0_inv, r1, r2, a_m: 0 };
        f.a_m = f.to_mont(a_coeff % p);
        f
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
    fn mul(&self, a: u64, b: u64) -> u64 {
        let t = (a as u128) * (b as u128);
        let m = (t as u64).wrapping_mul(self.n0_inv);
        let u = ((t + (m as u128) * (self.p as u128)) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
    #[inline(always)]
    fn sqr(&self, a: u64) -> u64 { self.mul(a, a) }
    #[inline(always)]
    fn to_mont(&self, x: u64) -> u64 { self.mul(x, self.r2) }
    #[inline(always)]
    fn from_mont(&self, x: u64) -> u64 {
        let m = x.wrapping_mul(self.n0_inv);
        let u = (((x as u128) + (m as u128) * (self.p as u128)) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
    #[inline(always)]
    fn inv_std(&self, a: u64) -> u64 {
        // Extended Euclidean algorithm in i128 for standard representation
        let mut t: i128 = 0;
        let mut newt: i128 = 1;
        let mut r: i128 = self.p as i128;
        let mut newr: i128 = (a % self.p) as i128;
        while newr != 0 {
            let q = r / newr;
            let tmp_t = t - q * newt; t = newt; newt = tmp_t;
            let tmp_r = r - q * newr; r = newr; newr = tmp_r;
        }
        if t < 0 { t += self.p as i128; }
        t as u64
    }
    #[inline(always)]
    fn inv_mont(&self, a_m: u64) -> u64 {
        // a_m = a*R; from_mont(a_m) = a; inv_std(a) = a^{-1}; to_mont = a^{-1}*R
        let a = self.from_mont(a_m);
        let ia = self.inv_std(a);
        self.to_mont(ia)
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
#[inline(always)]
fn mul_r(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}
fn modinv_u64(a: u64, m: u64) -> u64 {
    let mut t: i128 = 0;
    let mut newt: i128 = 1;
    let mut r: i128 = m as i128;
    let mut newr: i128 = (a % m) as i128;
    while newr != 0 {
        let q = r / newr;
        let tmp_t = t - q * newt; t = newt; newt = tmp_t;
        let tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if t < 0 { t += m as i128; }
    t as u64
}

fn add_aff_m(f: &MontField, p1: Option<(u64, u64)>, p2: Option<(u64, u64)>) -> Option<(u64, u64)> {
    match (p1, p2) {
        (None, q) => q,
        (p, None) => p,
        (Some((x1, y1)), Some((x2, y2))) => {
            if x1 == x2 {
                if f.add(y1, y2) == 0 { return None; }
                let xx = f.sqr(x1);
                let num = f.add(f.add(f.add(xx, xx), xx), f.a_m);
                let den = f.add(y1, y1);
                let lam = f.mul(num, f.inv_mont(den));
                let x3 = f.sub(f.sub(f.sqr(lam), x1), x2);
                let y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1);
                Some((x3, y3))
            } else {
                let lam = f.mul(f.sub(y2, y1), f.inv_mont(f.sub(x2, x1)));
                let x3 = f.sub(f.sub(f.sqr(lam), x1), x2);
                let y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1);
                Some((x3, y3))
            }
        }
    }
}

fn mul_aff_m(f: &MontField, mut k: u64, mut base: Option<(u64, u64)>) -> Option<(u64, u64)> {
    let mut acc: Option<(u64, u64)> = None;
    while k > 0 {
        if (k & 1) != 0 { acc = add_aff_m(f, acc, base); }
        base = add_aff_m(f, base, base);
        k >>= 1;
    }
    acc
}

// 4-lane tree Montgomery batch inversion for W=64 elements in Montgomery form
#[inline(always)]
fn batch_inv_64(f: &MontField, dx: &[u64; W], inv_dx: &mut [u64; W]) {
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
    let inv_tot = f.inv_mont(tot);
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
}

impl DpTable {
    fn with_slots(cap_hint: usize) -> Self {
        let cap = cap_hint.next_power_of_two().max(1024);
        Self { slots: vec![DpSlot::default(); cap], mask: cap - 1, count: 0 }
    }
    #[cold]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let mut ns = vec![DpSlot::default(); new_cap];
        for s in &self.slots {
            if s.key != 0 {
                let mut h = (mix64(s.key - 1) as usize) & new_mask;
                while ns[h].key != 0 { h = (h + 1) & new_mask; }
                ns[h] = *s;
            }
        }
        self.slots = ns;
        self.mask = new_mask;
    }
    #[inline(always)]
    fn probe_or_insert(&mut self, x: u64, a: u64, b: u64) -> Option<(u64, u64)> {
        if self.count * 10 >= self.slots.len() * 6 { self.grow(); }
        let target = x + 1;
        let mut h = (mix64(x) as usize) & self.mask;
        loop {
            let s = unsafe { *self.slots.get_unchecked(h) };
            if s.key == 0 {
                unsafe { *self.slots.get_unchecked_mut(h) = DpSlot { key: target, a, b }; }
                self.count += 1;
                return None;
            }
            if s.key == target { return Some((s.a, s.b)); }
            h = (h + 1) & self.mask;
        }
    }
}

#[derive(Clone)]
struct Job {
    id: usize,
    p: u64,
    a_coeff: u64,
    r: u64,
    px: u64,
    py: u64,
    target_n: u64,
    m: usize,
    db: u32,
    emode: u8, // 2 = det (index+1), 1 = rand (uniform != i0)
    seed: u64,
    max_adds: u64,
    trace_steps: u64,
}

struct SolveOut {
    id: usize,
    solved: bool,
    k_rec: u64,
    adds: u64,
    dps: u64,
    escapes: u64,
    cap_restarts: u64,
    cyc_respawns: u64,
    trace_xor: u64,
}

fn spawn_walker(
    f: &MontField,
    p_m: (u64, u64),
    q_m: (u64, u64),
    r: u64,
    rng: &mut SplitMix64,
) -> (u64, u64, u64, u64, u64) {
    // Returns (x_std, x_m, y_m, a, b) after canonical negation fold
    loop {
        let a0 = 1 + rng.next_mod(r - 1);
        let b0 = 1 + rng.next_mod(r - 1);
        if let Some((xm, ym)) = add_aff_m(f, mul_aff_m(f, a0, Some(p_m)), mul_aff_m(f, b0, Some(q_m))) {
            let x_std = f.from_mont(xm);
            let y_std = f.from_mont(ym);
            if y_std > f.half {
                let ym_neg = if ym == 0 { 0 } else { f.p - ym };
                return (x_std, xm, ym_neg, neg_r(a0, r), neg_r(b0, r));
            } else {
                return (x_std, xm, ym, a0, b0);
            }
        }
    }
}

fn run_job(jb: &Job) -> SolveOut {
    let f = MontField::new(jb.p, jb.a_coeff);
    let r = jb.r;
    let p_m = (f.to_mont(jb.px), f.to_mont(jb.py));
    let q_m = mul_aff_m(&f, jb.target_n, Some(p_m)).unwrap();

    // Independent RNG streams: group-major jump table, identical walker starts across m/DB/escape
    let mut tab_rng = SplitMix64::new(mix64(jb.seed ^ 0x517cc1b727220a95));
    let mut start_rng = SplitMix64::new(mix64(jb.seed ^ 0xa5a5a5a55a5a5a5a));
    let mut esc_rng = SplitMix64::new(mix64(jb.seed ^ 0x123456789abcdef0));

    let m = jb.m;
    let total_j = m * J;
    let mut jx_m = vec![0u64; total_j];
    let mut jy_m = vec![0u64; total_j];
    let mut ja = vec![0u64; total_j];
    let mut jb_c = vec![0u64; total_j];
    for g in 0..m {
        for i in 0..J {
            loop {
                let ca = 1 + tab_rng.next_mod(r - 1);
                let cb = 1 + tab_rng.next_mod(r - 1);
                if let Some((xm, ym)) = add_aff_m(&f, mul_aff_m(&f, ca, Some(p_m)), mul_aff_m(&f, cb, Some(q_m))) {
                    let ix = g * J + i;
                    jx_m[ix] = xm; jy_m[ix] = ym; ja[ix] = ca; jb_c[ix] = cb;
                    break;
                }
            }
        }
    }

    let mut wx_s = [0u64; W];
    let mut wx_m = [0u64; W];
    let mut wy_m = [0u64; W];
    let mut wa = [0u64; W];
    let mut wb = [0u64; W];
    let mut hist = [[u64::MAX; 16]; W];
    let mut hpos = [0usize; W];
    let mut hlen = [0usize; W];
    let mut pend_esc = [false; W];
    let mut age = [0u64; W];

    for w in 0..W {
        let (xs, xm, ym, a0, b0) = spawn_walker(&f, p_m, q_m, r, &mut start_rng);
        wx_s[w] = xs; wx_m[w] = xm; wy_m[w] = ym; wa[w] = a0; wb[w] = b0;
        hist[w][0] = xs; hpos[w] = 1; hlen[w] = 1;
    }

    let dp_mask: u64 = if jb.db == 0 { 0 } else { (1u64 << jb.db) - 1 };
    let trail_cap: u64 = 40u64 << jb.db;
    let mut dp = DpTable::with_slots(4096);

    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut escapes: u64 = 0;
    let mut cap_restarts: u64 = 0;
    let mut cyc_respawns: u64 = 0;
    let mut trace_xor: u64 = 0;

    let mut j_idx = [0usize; W];
    let mut dx = [0u64; W];
    let mut dy = [0u64; W];
    let mut inv_dx = [0u64; W];
    let step_limit = if jb.trace_steps > 0 { jb.trace_steps } else { jb.max_adds };
    let rand_mode = jb.emode == 1;

    while adds < step_limit {
        let mut any_zero = false;
        for w in 0..W {
            let base = (mix64(wx_s[w]) as usize) & (J - 1);
            let i = if pend_esc[w] {
                pend_esc[w] = false;
                escapes += 1;
                if rand_mode {
                    let delta = 1 + (esc_rng.next_u64() % ((J - 1) as u64)) as usize;
                    (base + delta) & (J - 1)
                } else {
                    (base + 1) & (J - 1)
                }
            } else {
                base
            };
            let ix = (w % m) * J + i;
            j_idx[w] = ix;
            let d = f.sub(jx_m[ix], wx_m[w]);
            dx[w] = d;
            dy[w] = f.sub(jy_m[ix], wy_m[w]);
            if d == 0 { any_zero = true; }
        }

        if !any_zero {
            batch_inv_64(&f, &dx, &mut inv_dx);
        } else {
            let mut dx_safe = dx;
            for w in 0..W { if dx_safe[w] == 0 { dx_safe[w] = f.r1; } }
            batch_inv_64(&f, &dx_safe, &mut inv_dx);
        }

        for w in 0..W {
            adds += 1;
            let ix = j_idx[w];
            let opt_pt = if dx[w] != 0 {
                let lam = f.mul(dy[w], inv_dx[w]);
                let x3 = f.sub(f.sub(f.sqr(lam), wx_m[w]), jx_m[ix]);
                let y3 = f.sub(f.mul(lam, f.sub(wx_m[w], x3)), wy_m[w]);
                Some((x3, y3))
            } else {
                add_aff_m(&f, Some((wx_m[w], wy_m[w])), Some((jx_m[ix], jy_m[ix])))
            };

            let (nx_m, ny_m) = match opt_pt {
                Some(pt) => pt,
                None => {
                    let (xs, xm, ym, a0, b0) = spawn_walker(&f, p_m, q_m, r, &mut esc_rng);
                    wx_s[w] = xs; wx_m[w] = xm; wy_m[w] = ym; wa[w] = a0; wb[w] = b0;
                    hist[w] = [u64::MAX; 16]; hist[w][0] = xs; hpos[w] = 1; hlen[w] = 1;
                    pend_esc[w] = false; age[w] = 0; cyc_respawns += 1;
                    continue;
                }
            };

            let ea = add_r(wa[w], ja[ix], r);
            let eb = add_r(wb[w], jb_c[ix], r);
            let nx_s = f.from_mont(nx_m);
            let ny_s = f.from_mont(ny_m);
            let (yc_m, ac, bc) = if ny_s > f.half {
                (if ny_m == 0 { 0 } else { f.p - ny_m }, neg_r(ea, r), neg_r(eb, r))
            } else {
                (ny_m, ea, eb)
            };

            wx_s[w] = nx_s; wx_m[w] = nx_m; wy_m[w] = yc_m; wa[w] = ac; wb[w] = bc;
            age[w] += 1;

            if jb.trace_steps > 0 {
                trace_xor = trace_xor.rotate_left(7) ^ nx_s ^ (adds << 1);
                if adds >= step_limit {
                    return SolveOut { id: jb.id, solved: false, k_rec: 0, adds, dps, escapes, cap_restarts, cyc_respawns, trace_xor };
                }
            }

            // DP check (DP-continuing)
            if (nx_s & dp_mask) == 0 {
                dps += 1;
                age[w] = 0;
                if let Some((a0, b0)) = dp.probe_or_insert(nx_s, ac, bc) {
                    if b0 != bc && jb.trace_steps == 0 {
                        let num = sub_r(ac, a0, r);
                        let den = sub_r(b0, bc, r);
                        let k_rec = mul_r(num, modinv_u64(den, r), r);
                        return SolveOut {
                            id: jb.id, solved: true, k_rec, adds, dps,
                            escapes, cap_restarts, cyc_respawns, trace_xor,
                        };
                    }
                }
            }

            // Cycle detection over lags 2..16 (hpos points to next write slot; most recent written is hpos-1)
            let hp = hpos[w];
            let hl = hlen[w];
            let mut lag_hit: usize = 0;
            let max_l = hl.min(16);
            for l in 2..=max_l {
                if hist[w][(hp + 16 - l) & 15] == nx_s {
                    lag_hit = l;
                    break;
                }
            }
            hist[w][hp & 15] = nx_s;
            hpos[w] = (hp + 1) & 15;
            if hl < 16 { hlen[w] = hl + 1; }

            if lag_hit >= 2 && lag_hit <= 4 {
                pend_esc[w] = true;
            }

            if age[w] >= trail_cap {
                let (xs, xm, ym, a0, b0) = spawn_walker(&f, p_m, q_m, r, &mut esc_rng);
                wx_s[w] = xs; wx_m[w] = xm; wy_m[w] = ym; wa[w] = a0; wb[w] = b0;
                hist[w] = [u64::MAX; 16]; hist[w][0] = xs; hpos[w] = 1; hlen[w] = 1;
                pend_esc[w] = false; age[w] = 0; cap_restarts += 1;
            }
        }
    }

    SolveOut { id: jb.id, solved: false, k_rec: 0, adds, dps, escapes, cap_restarts, cyc_respawns, trace_xor }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: {} <jobs.tsv> <threads> <out.tsv>", args[0]);
        std::process::exit(2);
    }
    let f = BufReader::new(File::open(&args[1]).unwrap());
    let mut jobs = Vec::new();
    for line in f.lines() {
        let l = line.unwrap();
        if l.is_empty() || l.starts_with('#') { continue; }
        let p: Vec<&str> = l.split('\t').collect();
        jobs.push(Job {
            id: p[0].parse().unwrap(),
            p: p[1].parse().unwrap(),
            a_coeff: p[2].parse().unwrap(),
            r: p[3].parse().unwrap(),
            px: p[4].parse().unwrap(),
            py: p[5].parse().unwrap(),
            target_n: p[6].parse().unwrap(),
            m: p[7].parse().unwrap(),
            db: p[8].parse().unwrap(),
            emode: p[9].parse().unwrap(),
            seed: p[10].parse().unwrap(),
            max_adds: p[11].parse().unwrap(),
            trace_steps: p[12].parse().unwrap(),
        });
    }
    let nthreads: usize = args[2].parse().unwrap();
    let n = jobs.len();
    let jobs_arc = Arc::new(jobs);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let t0 = Instant::now();

    let mut handles = Vec::new();
    for _ in 0..nthreads.max(1).min(n.max(1)) {
        let ja = Arc::clone(&jobs_arc);
        let ni = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut local = Vec::new();
            loop {
                let i = ni.fetch_add(1, Ordering::Relaxed);
                if i >= ja.len() { break; }
                local.push(run_job(&ja[i]));
            }
            local
        }));
    }
    let mut out = Vec::with_capacity(n);
    for h in handles { out.extend(h.join().unwrap()); }
    out.sort_by_key(|x| x.id);
    let dt = t0.elapsed().as_secs_f64();
    let tot_adds: u64 = out.iter().map(|x| x.adds).sum();
    let n_solved: usize = out.iter().filter(|x| x.solved).count();
    eprintln!(
        "Completed {} jobs ({} solved, {:.3} B adds) in {:.2} s on {} threads ({:.1} M adds/s)",
        n, n_solved, (tot_adds as f64) / 1e9, dt, nthreads, (tot_adds as f64) / (dt * 1e6)
    );

    let mut w = BufWriter::new(File::create(&args[3]).unwrap());
    writeln!(w, "id\tsolved\tk_rec\tadds\tdps\tescapes\tcap_restarts\tcyc_respawns\ttrace_xor").unwrap();
    for o in out {
        writeln!(
            w, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            o.id, if o.solved { 1 } else { 0 }, o.k_rec, o.adds, o.dps,
            o.escapes, o.cap_restarts, o.cyc_respawns, o.trace_xor
        ).unwrap();
    }
}
