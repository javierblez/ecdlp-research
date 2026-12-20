// Clean diagnostic: track 1-step, 2-step, 3-step, 4-step, and full-state lag 5..8
// triggers independently (first occurrence per trap, no masking!) on 800M steps (8 threads = 10s).
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::sync::{Arc, Mutex};
use std::thread;

const W: usize = 32;
const MASK56: u64 = (1u64 << 56) - 1;

#[derive(Clone, Copy)]
struct SplitMix64(u64);
impl SplitMix64 {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_mod(&mut self, n: u64) -> u64 {
        let lim = u64::MAX - (u64::MAX % n);
        loop { let v = self.next_u64(); if v < lim { return v % n; } }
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
struct PmField { p: u64, c: u64 }
impl PmField {
    fn new(p: u64) -> Self { Self { p, c: (1u64 << 56) - p } }
    #[inline(always)] fn add(&self, a: u64, b: u64) -> u64 { let s = a + b; let (d, u) = s.overflowing_sub(self.p); if u { s } else { d } }
    #[inline(always)] fn sub(&self, a: u64, b: u64) -> u64 { let (d, u) = a.overflowing_sub(b); if u { d.wrapping_add(self.p) } else { d } }
    #[inline(always)] fn mul(&self, a: u64, b: u64) -> u64 {
        let prod = (a as u128) * (b as u128);
        let lo = (prod as u64) & MASK56; let hi = (prod >> 56) as u64;
        let t = (lo as u128) + (hi as u128) * (self.c as u128);
        let r = ((t as u64) & MASK56) + ((t >> 56) as u64) * self.c;
        let (d, u) = r.overflowing_sub(self.p); if u { r } else { d }
    }
    #[inline(always)] fn sqr(&self, a: u64) -> u64 { self.mul(a, a) }
    fn inv(&self, a: u64) -> u64 {
        let mut res = 1u64; let mut base = a; let mut e = self.p - 2;
        while e > 0 { if e & 1 != 0 { res = self.mul(res, base); } base = self.sqr(base); e >>= 1; }
        res
    }
}
fn add_aff(f: &PmField, p1: Option<(u64, u64)>, p2: Option<(u64, u64)>) -> Option<(u64, u64)> {
    match (p1, p2) {
        (None, q) => q, (p, None) => p,
        (Some((x1, y1)), Some((x2, y2))) => {
            if x1 == x2 {
                if f.add(y1, y2) == 0 { return None; }
                let x1_2 = f.mul(x1, x1);
                let lam = f.mul(f.add(f.add(x1_2, x1_2), x1_2), f.inv(f.add(y1, y1)));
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
fn mul_aff(f: &PmField, mut k: u64, mut base: Option<(u64, u64)>) -> Option<(u64, u64)> {
    let mut acc = None;
    while k > 0 { if k & 1 != 0 { acc = add_aff(f, acc, base); } base = add_aff(f, base, base); k >>= 1; }
    acc
}
fn batch_inv_32(f: &PmField, dx: &[u64; W], inv_dx: &mut [u64; W]) {
    let mut pref = [0u64; W];
    pref[0] = dx[0];
    for i in 1..W { pref[i] = f.mul(pref[i - 1], dx[i]); }
    let mut inv = f.inv(pref[W - 1]);
    for i in (1..W).rev() { inv_dx[i] = f.mul(inv, pref[i - 1]); inv = f.mul(inv, dx[i]); }
    inv_dx[0] = inv;
}

fn fmt_seq(xs: &[u64; 12], pes: &[bool; 12]) -> String {
    let mut uniq = Vec::new();
    let mut seq = String::new();
    for k in (0..12).rev() {
        let xv = xs[k];
        let id = if let Some(pos) = uniq.iter().position(|&u| u == xv) { pos } else { uniq.push(xv); uniq.len() - 1 };
        let ch = (b'A' + (id as u8)) as char;
        seq.push(ch);
        if pes[k] { seq.push('*'); }
        seq.push(' ');
    }
    seq
}

fn main() {
    let lines: Vec<String> = BufReader::new(File::open("/home/rou/src/ecdlp/work/t2361/curves56_t2361.tsv").unwrap())
        .lines().map(|l| l.unwrap()).collect();

    let agg = Arc::new(Mutex::new(([[0u64; 2]; 5], [[0u64; 2]; 9], 0u64, 0u64, Vec::<String>::new())));
    let mut handles = Vec::new();
    for tid in 0..16usize {
        let line = lines[tid % lines.len()].clone();
        let agg = Arc::clone(&agg);
        handles.push(thread::spawn(move || {
            let cols: Vec<&str> = line.split('\t').collect();
            let f = PmField::new(cols[1].parse().unwrap());
            let r: u64 = cols[3].parse().unwrap();
            let px: u64 = cols[4].parse().unwrap();
            let py: u64 = cols[5].parse().unwrap();
            let mut rng = SplitMix64::new(0xdeadbeef12345678u64 ^ ((tid as u64 + 1) * 0x9e3779b97f4a7c15));
            let q = mul_aff(&f, 1 + rng.next_mod(r - 1), Some((px, py))).unwrap();
            let j_size = 256usize;
            let j_mask = (j_size - 1) as u64;
            let mut jx = vec![0u64; j_size]; let mut jy = vec![0u64; j_size];
            for k in 0..j_size {
                loop {
                    let a = 1 + rng.next_mod(r - 1); let b = 1 + rng.next_mod(r - 1);
                    if let Some((x, y)) = add_aff(&f, mul_aff(&f, a, Some((px, py))), mul_aff(&f, b, Some(q))) {
                        jx[k] = x; jy[k] = y; break;
                    }
                }
            }
            let spawn = |rng: &mut SplitMix64| -> (u64, u64) {
                loop {
                    let a = 1 + rng.next_mod(r - 1); let b = 1 + rng.next_mod(r - 1);
                    if let Some((x, y)) = add_aff(&f, mul_aff(&f, a, Some((px, py))), mul_aff(&f, b, Some(q))) {
                        let yf = if y & 1 != 0 { f.p - y } else { y };
                        return (x, yf);
                    }
                }
            };

            let mut wx = [0u64; W]; let mut wy = [0u64; W];
            let mut hist = [[u64::MAX; 16]; W];
            let mut pe_hist = [[false; 16]; W];
            let mut pend_esc = [false; W];
            let mut b_pow = [1u64; W]; let mut b_lam = [0u64; W];
            let mut b_x = [u64::MAX; W]; let mut b_h1 = [u64::MAX; W]; let mut b_h2 = [u64::MAX; W]; let mut b_h3 = [u64::MAX; W]; let mut b_pe = [false; W];

            // For each of 5 detectors independently: countdown (0=idle, >0=waiting 32 steps to verify cycle),
            // plus cooldown so one burst/trap is counted at most once per detector before respawn!
            let mut cd = [[0u8; 5]; W];
            let mut locked = [[false; 5]; W]; // once a detector fires for a true trap, stay locked until respawn
            let mut lag2_snap = [0usize; W];
            let mut snap_x = [[0u64; 12]; W];
            let mut snap_pe = [[false; 12]; W];

            for w in 0..W {
                let (x, y) = spawn(&mut rng);
                wx[w] = x; wy[w] = y; hist[w][0] = x; b_x[w] = x;
            }

            let mut counts = [[0u64; 2]; 5];
            let mut hit2_by_lag = [[0u64; 2]; 9];
            let mut brent_total = 0u64;
            let mut fp_examples = Vec::new();

            let total_steps = 400_000_000u64; // 16 threads x 400M = 6.4B adds in ~18s!
            let mut adds = 0u64;
            let mut j_idx = [0usize; W]; let mut dx = [0u64; W]; let mut dy = [0u64; W]; let mut inv_dx = [0u64; W];
            let mut nx = [0u64; W]; let mut ny = [0u64; W];

            while adds < total_steps {
                let mut any_zero = false;
                for w in 0..W {
                    let base = part_idx(wx[w], j_mask);
                    let k = if pend_esc[w] { pend_esc[w] = false; (base + 1) & (j_size - 1) } else { base };
                    j_idx[w] = k;
                    let d = f.sub(jx[k], wx[w]);
                    dx[w] = d; dy[w] = f.sub(jy[k], wy[w]);
                    if d == 0 { any_zero = true; }
                }
                if any_zero { for w in 0..W { if dx[w] == 0 { dx[w] = 1; } } }
                batch_inv_32(&f, &dx, &mut inv_dx);
                for w in 0..W {
                    let k = j_idx[w];
                    let lam = f.mul(dy[w], inv_dx[w]);
                    let x3 = f.sub(f.sub(f.mul(lam, lam), wx[w]), jx[k]);
                    let y3 = f.sub(f.mul(lam, f.sub(wx[w], x3)), wy[w]);
                    let yf = if y3 & 1 != 0 { f.p - y3 } else { y3 };
                    nx[w] = x3; ny[w] = yf;
                }
                for w in 0..W {
                    adds += 1;
                    let xr = nx[w];
                    wx[w] = xr; wy[w] = ny[w];
                    let hit24 = (xr == hist[w][1]) || (xr == hist[w][2]) || (xr == hist[w][3]);

                    // Evaluate all 5 detectors independently (lags p in 5..=8)
                    let mut fired = [false; 5];
                    let mut lag2_p = 0usize;
                    for p in 5..=8 {
                        if xr == hist[w][p - 1] {
                            fired[0] = true;
                            if hist[w][0] == hist[w][p] {
                                fired[1] = true;
                                if lag2_p == 0 { lag2_p = p; }
                                if hist[w][1] == hist[w][p + 1] {
                                    fired[2] = true;
                                    if hist[w][2] == hist[w][p + 2] {
                                        fired[3] = true;
                                        if hist[w][3] == hist[w][p + 3] && hit24 == pe_hist[w][p - 1] {
                                            fired[4] = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for bit in 0..5 {
                        if fired[bit] && !locked[w][bit] && cd[w][bit] == 0 {
                            cd[w][bit] = 32;
                            if bit == 1 {
                                lag2_snap[w] = lag2_p;
                                snap_x[w][0] = xr;
                                snap_pe[w][0] = hit24;
                                for k in 0..11 {
                                    snap_x[w][k + 1] = hist[w][k];
                                    snap_pe[w][k + 1] = pe_hist[w][k];
                                }
                            }
                        }
                    }

                    for k in (1..16).rev() {
                        hist[w][k] = hist[w][k - 1];
                        pe_hist[w][k] = pe_hist[w][k - 1];
                    }
                    hist[w][0] = xr;
                    pe_hist[w][0] = hit24;
                    if hit24 { pend_esc[w] = true; }

                    // Check countdowns
                    for bit in 0..5 {
                        if cd[w][bit] > 0 {
                            cd[w][bit] -= 1;
                            if cd[w][bit] == 0 {
                                let mut is_cyc = false;
                                for p in 1..=12 {
                                    if hist[w][0] == hist[w][p] && hist[w][1] == hist[w][p + 1] && hist[w][2] == hist[w][p + 2] && hist[w][3] == hist[w][p + 3] && pe_hist[w][0] == pe_hist[w][p] {
                                        is_cyc = true; break;
                                    }
                                }
                                let cls = if is_cyc { 1 } else { 0 };
                                counts[bit][cls] += 1;
                                if is_cyc { locked[w][bit] = true; }
                                if bit == 1 {
                                    hit2_by_lag[lag2_snap[w]][cls] += 1;
                                    if cls == 0 && fp_examples.len() < 3 {
                                        fp_examples.push(format!("lag={}: {}", lag2_snap[w], fmt_seq(&snap_x[w], &snap_pe[w])));
                                    }
                                }
                            }
                        }
                    }

                    // Exact Brent check
                    b_lam[w] += 1;
                    let b_hit = xr == b_x[w] && hist[w][1] == b_h1[w] && hist[w][2] == b_h2[w] && hist[w][3] == b_h3[w] && pend_esc[w] == b_pe[w];
                    if b_hit {
                        brent_total += 1;
                        // Any pending countdowns on this walker are TRUE traps!
                        for bit in 0..5 {
                            if cd[w][bit] > 0 {
                                counts[bit][1] += 1;
                                if bit == 1 { hit2_by_lag[lag2_snap[w]][1] += 1; }
                            }
                            cd[w][bit] = 0;
                            locked[w][bit] = false;
                        }
                        let (x, y) = spawn(&mut rng);
                        wx[w] = x; wy[w] = y;
                        hist[w] = [u64::MAX; 16]; hist[w][0] = x;
                        pe_hist[w] = [false; 16]; pend_esc[w] = false;
                        b_pow[w] = 1; b_lam[w] = 0; b_x[w] = x; b_h1[w] = u64::MAX; b_h2[w] = u64::MAX; b_h3[w] = u64::MAX; b_pe[w] = false;
                    } else if b_lam[w] == b_pow[w] {
                        b_x[w] = xr; b_h1[w] = hist[w][1]; b_h2[w] = hist[w][2]; b_h3[w] = hist[w][3]; b_pe[w] = pend_esc[w];
                        if b_pow[w] < 256 { b_pow[w] <<= 1; }
                        b_lam[w] = 0;
                    }
                }
            }
            let mut g = agg.lock().unwrap();
            for bit in 0..5 { g.0[bit][0] += counts[bit][0]; g.0[bit][1] += counts[bit][1]; }
            for p in 5..=8 { g.1[p][0] += hit2_by_lag[p][0]; g.1[p][1] += hit2_by_lag[p][1]; }
            g.2 += brent_total;
            g.3 += adds;
            for ex in fp_examples { if g.4.len() < 12 { g.4.push(ex); } }
        }));
    }
    for h in handles { h.join().unwrap(); }
    let g = agg.lock().unwrap();
    let adds = g.3 as f64;
    println!("=== Independent Detector Diagnostic over {:.2}B adds (Brent true traps = {}, rate = {:.3}e-7) ===", adds / 1e9, g.2, g.2 as f64 / adds * 1e7);
    let names = ["1-step (xr==h[p-1])", "2-step (xr,h0)", "3-step (xr,h0,h1)", "4-step (xr..h2)", "full-state (xr..h3+pe)"];
    for bit in 0..5 {
        let fp = g.0[bit][0]; let tr = g.0[bit][1]; let tot = fp + tr;
        println!("  {:24}: total={:4} ({:.3}e-7) | TRUE={:4} | FP={:4} ({:.1}% FP) | ratio_vs_brent={:.3}x",
            names[bit], tot, tot as f64 / adds * 1e7, tr, fp,
            if tot > 0 { 100.0 * fp as f64 / tot as f64 } else { 0.0 },
            tot as f64 / g.2 as f64);
    }
    println!("2-step by lag p=5..8:");
    for p in 5..=8 {
        println!("  lag={}: TRUE={:4}, FP={:4}", p, g.1[p][1], g.1[p][0]);
    }
    println!("Sample 2-step FP sequences (* = hit24 escape triggered on that step):");
    for ex in &g.4 { println!("  {}", ex); }
}
