// Fresh independent Rust calibration engine for T-2403:
// Certifies 64 fresh short-Weierstrass curves (4 per (h in {1,2,4,8}, bits in {20,24,28,32}))
// with exact full group order #E(F_p) = N = h * r (r prime of exact bit-length `bits`).
// Runs 60 paired trials/curve across eps in {0.00, 0.05, 0.15, 0.30} (240 trials per (h, width, eps)
// cell; 15,360 paired trials = 30,720 ECDLP solves) comparing:
//   (1) Cofactor-aware Pohlig-Hellman + Bayesian posterior-priority 4-bit BSC BSGS, and
//   (2) Naive full-order N = h*r Bayesian posterior-priority 4-bit BSC BSGS.
// Every recovered scalar is verified k_rec == k_true and [k_rec]P == Q on E(F_p).
// Uses deterministic SplitMix64 (fresh seed 0x2403_D0A5...) and counts exact EC group ops.
use std::collections::HashMap;
use std::fs::File;
use std::io::Write;
use std::thread;

#[inline]
fn mul_mod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % (m as u128)) as u64
}

fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    a %= m;
    while e > 0 {
        if e & 1 == 1 { r = mul_mod(r, a, m); }
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    r
}

#[inline]
fn inv_mod_prime(a: u64, p: u64) -> u64 {
    // Iterative extended GCD in i64 (p < 2^37, fits easily in i64)
    let mut t: i64 = 0;
    let mut newt: i64 = 1;
    let mut r: i64 = p as i64;
    let mut newr: i64 = (a % p) as i64;
    while newr != 0 {
        let q = r / newr;
        let tmp_t = t - q * newt;
        t = newt;
        newt = tmp_t;
        let tmp_r = r - q * newr;
        r = newr;
        newr = tmp_r;
    }
    if t < 0 { t += p as i64; }
    t as u64
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for &p in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p { return true; }
        if n % p == 0 { return false; }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d & 1 == 0 { d >>= 1; s += 1; }
    for &a in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = pow_mod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        let mut ok = false;
        for _ in 1..s {
            x = mul_mod(x, x, n);
            if x == n - 1 { ok = true; break; }
        }
        if !ok { return false; }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Pt {
    Inf,
    Aff(u64, u64),
}

#[inline]
fn ec_add(p1: Pt, p2: Pt, a: u64, p: u64) -> Pt {
    match (p1, p2) {
        (Pt::Inf, q) => q,
        (q, Pt::Inf) => q,
        (Pt::Aff(x1, y1), Pt::Aff(x2, y2)) => {
            if x1 == x2 {
                if (y1 + y2) % p == 0 { return Pt::Inf; }
                let num = (mul_mod(3, mul_mod(x1, x1, p), p) + a) % p;
                let den = (2 * y1) % p;
                let lam = mul_mod(num, inv_mod_prime(den, p), p);
                let x3 = (mul_mod(lam, lam, p) + 2 * p - x1 - x2) % p;
                let y3 = (mul_mod(lam, (x1 + p - x3) % p, p) + p - y1) % p;
                Pt::Aff(x3, y3)
            } else {
                let num = if y2 >= y1 { y2 - y1 } else { y2 + p - y1 };
                let den = if x2 >= x1 { x2 - x1 } else { x2 + p - x1 };
                let lam = mul_mod(num, inv_mod_prime(den, p), p);
                let x3 = (mul_mod(lam, lam, p) + 2 * p - x1 - x2) % p;
                let y3 = (mul_mod(lam, (x1 + p - x3) % p, p) + p - y1) % p;
                Pt::Aff(x3, y3)
            }
        }
    }
}

#[inline]
fn ec_neg(pt: Pt, p: u64) -> Pt {
    match pt {
        Pt::Inf => Pt::Inf,
        Pt::Aff(x, y) => Pt::Aff(x, if y == 0 { 0 } else { p - y }),
    }
}

fn ec_mul(mut k: u64, mut base: Pt, a: u64, p: u64) -> Pt {
    let mut acc = Pt::Inf;
    while k > 0 {
        if k & 1 == 1 { acc = ec_add(acc, base, a, p); }
        base = ec_add(base, base, a, p);
        k >>= 1;
    }
    acc
}

fn ec_mul_counted(k: u64, base: Pt, a: u64, p: u64, ops: &mut u64) -> Pt {
    if k == 0 { return Pt::Inf; }
    let top = 63 - k.leading_zeros();
    let mut acc = base;
    for bit in (0..top).rev() {
        acc = ec_add(acc, acc, a, p);
        *ops += 1;
        if (k >> bit) & 1 == 1 {
            acc = ec_add(acc, base, a, p);
            *ops += 1;
        }
    }
    acc
}

fn find_point(a: u64, b: u64, p: u64, start_x: u64) -> Pt {
    let mut x = start_x % p;
    loop {
        let rhs = (mul_mod(mul_mod(x, x, p), x, p) + mul_mod(a, x, p) + b) % p;
        if rhs != 0 && pow_mod(rhs, (p - 1) / 2, p) == 1 {
            let y = pow_mod(rhs, (p + 1) / 4, p);
            if y != 0 { return Pt::Aff(x, y); }
        }
        x = (x + 1) % p;
    }
}

fn bsgs_order_cofactor(pt: Pt, a: u64, p: u64, h: u64, bits: u32) -> Option<u64> {
    let bound = (2.0 * (p as f64).sqrt()).ceil() as u64 + 2;
    let m = ((2 * bound) as f64).sqrt().ceil() as u64 + 1;
    let mut baby: HashMap<Pt, u64> = HashMap::with_capacity(m as usize + 2);
    let mut cur = Pt::Inf;
    for j in 0..m {
        baby.entry(cur).or_insert(j);
        cur = ec_add(cur, pt, a, p);
    }
    let step = ec_mul(m, pt, a, p);
    let start = (p + 1).saturating_sub(bound);
    let mut gamma = ec_mul(start, pt, a, p);
    let max_i = (2 * bound) / m + 2;
    let mut cands = Vec::new();
    for i in 0..=max_i {
        if let Some(&j) = baby.get(&ec_neg(gamma, p)) {
            let n = start + i * m + j;
            if n > 0 && ec_mul(n, pt, a, p) == Pt::Inf { cands.push(n); }
        }
        if let Some(&j) = baby.get(&gamma) {
            let base = start + i * m;
            if base > j {
                let n = base - j;
                if ec_mul(n, pt, a, p) == Pt::Inf { cands.push(n); }
            }
        }
        gamma = ec_add(gamma, step, a, p);
    }
    cands.sort_unstable();
    cands.dedup();
    let r_lo = 1u64 << (bits - 1);
    let r_hi = 1u64 << bits;
    let lo = p + 1 - bound;
    let hi = p + 1 + bound;
    let good: Vec<u64> = cands.into_iter().filter(|&n| {
        if n < lo || n > hi || n % h != 0 { return false; }
        let r = n / h;
        if r <= r_lo || r >= r_hi || !is_prime(r) { return false; }
        // Exact Hasse uniqueness: n^2 > 16*p and (n - (p+1))^2 <= 4*p
        let diff = (n as i128) - ((p as i128) + 1);
        if diff * diff > 4 * (p as i128) { return false; }
        if (n as u128) * (n as u128) <= 16u128 * (p as u128) { return false; }
        // Exact full order ord(P) == h * r
        if ec_mul(h, pt, a, p) == Pt::Inf { return false; }
        if h > 1 && ec_mul((h / 2) * r, pt, a, p) == Pt::Inf { return false; }
        true
    }).collect();
    if good.len() == 1 { Some(good[0] / h) } else { None }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        // Uniform on [0, 1) using top 53 bits
        ((self.next() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// Exact analytical expected rank E[rank(b_rem, eps)] for b_rem in {1, 2, 3, 4}
fn expected_rank(b_rem: usize, eps: f64) -> f64 {
    let om = 1.0 - eps;
    let binom = |n: usize, k: usize| -> usize {
        let mut num = 1usize;
        let mut den = 1usize;
        for i in 0..k { num *= n - i; den *= i + 1; }
        num / den
    };
    let mut e = 0.0f64;
    let mut r_start = 0usize;
    for d in 0..=b_rem {
        let cnt = binom(b_rem, d);
        let prob = (cnt as f64) * om.powi((b_rem - d) as i32) * eps.powi(d as i32);
        let avg_rank = (r_start as f64) + 0.5 * ((cnt - 1) as f64);
        e += prob * avg_rank;
        r_start += cnt;
    }
    e
}

fn solve_bsc4_bsgs(
    pt_p: Pt, q: Pt, h: u64, r: u64, y_obs: u8, eps: f64, a: u64, p: u64
) -> (u64, u64) {
    let mut ops = 0u64;
    let b_h = h.trailing_zeros() as usize;
    let b_rem = 4 - b_h;
    let k_h = 16 / h;

    // Step 1: Pohlig-Hellman torsion extraction c = k mod h
    let (c, p_sub, q_prime) = if h == 1 {
        (0u64, pt_p, q)
    } else {
        let p_tor = ec_mul_counted(r, pt_p, a, p, &mut ops);
        let q_tor = ec_mul_counted(r, q, a, p, &mut ops);
        let c_val = if q_tor == Pt::Inf {
            0u64
        } else if q_tor == p_tor {
            1u64
        } else {
            let mut cur = p_tor;
            let mut found_c = 0u64;
            for cc in 2..h {
                cur = ec_add(cur, p_tor, a, p);
                ops += 1;
                if cur == q_tor { found_c = cc; break; }
            }
            found_c
        };
        let mut ps = pt_p;
        for _ in 0..b_h {
            ps = ec_add(ps, ps, a, p);
            ops += 1;
        }
        let qp = if c_val == 0 {
            q
        } else if c_val == 1 {
            ops += 1;
            ec_add(q, ec_neg(pt_p, p), a, p)
        } else {
            let c_pt = ec_mul_counted(c_val, pt_p, a, p, &mut ops);
            ops += 1;
            ec_add(q, ec_neg(c_pt, p), a, p)
        };
        (c_val, ps, qp)
    };

    // Step 2: Precompute [u]p_sub for u=0..k_h-1 and b_base = [k_h]p_sub = [16]P
    let mut u_pts = vec![Pt::Inf; k_h as usize];
    u_pts[1] = p_sub;
    for u in 2..(k_h as usize) {
        u_pts[u] = ec_add(u_pts[u - 1], p_sub, a, p);
        ops += 1;
    }
    let b_base = ec_add(u_pts[(k_h - 1) as usize], p_sub, a, p);
    ops += 1;

    // Step 3: Optimal baby-step table size m on b_base = [16]P
    let l_len = (r + k_h - 1) / k_h;
    let er = expected_rank(b_rem, eps);
    let m_raw = (((0.5 + er) * (r as f64) / (k_h as f64)).sqrt().floor() as u64) + 1;
    let m = m_raw.min(l_len).max(1);
    let g_steps = (l_len + m - 1) / m;

    let mut baby: HashMap<Pt, u64> = HashMap::with_capacity(m as usize + 2);
    baby.insert(Pt::Inf, 0);
    let stride_pos = if m == 1 {
        b_base
    } else {
        baby.insert(b_base, 1);
        let mut cur = b_base;
        for j in 2..m {
            cur = ec_add(cur, b_base, a, p);
            ops += 1;
            baby.insert(cur, j);
        }
        ops += 1;
        ec_add(cur, b_base, a, p)
    };
    let stride = ec_neg(stride_pos, p);

    // Step 4: Posterior-ordered giant-step scan
    let y_hi = (y_obs >> b_h) & ((k_h - 1) as u8);
    let mut order: Vec<u64> = (0..k_h).collect();
    order.sort_by_key(|&u| (((u as u8) ^ y_hi).count_ones(), u));

    for u in order {
        let mut curr = if u == 0 {
            q_prime
        } else {
            ops += 1;
            ec_add(q_prime, ec_neg(u_pts[u as usize], p), a, p)
        };
        for g in 0..g_steps {
            if let Some(&j) = baby.get(&curr) {
                let t = g * m + j;
                let y_cand = u + k_h * t;
                if y_cand < r {
                    return (c + h * y_cand, ops);
                }
            }
            if g + 1 < g_steps {
                curr = ec_add(curr, stride, a, p);
                ops += 1;
            }
        }
    }
    unreachable!("Solution not found for h={} r={} y_obs={}", h, r, y_obs);
}

fn main() {
    let hs = [1u64, 2, 4, 8];
    let widths = [20u32, 24, 28, 32];
    let eps_list = [0.00f64, 0.05, 0.15, 0.30];
    let curves_per_cell = 4usize;
    let trials_per_curve = 60usize; // 4 * 60 = 240 trials per (h, width, eps) cell

    // Find 64 freshly certified curves (4 per (h, width)) using 4 threads across h
    let mut find_handles = Vec::new();
    for (hi, &h) in hs.iter().enumerate() {
        find_handles.push(thread::spawn(move || {
            let mut local_curves = Vec::new();
            for (wi, &bits) in widths.iter().enumerate() {
                let mut found = 0usize;
                // Target N = h * r near h * 0.68 * 2^bits so r is comfortably inside (2^(bits-1), 2^bits)
                let target_r = (1u64 << (bits - 1)) + (1u64 << (bits - 2)) + 2403 + (hi as u64) * 313 + (wi as u64) * 1009;
                let mut p = h * target_r + 17;
                while p % 4 != 3 { p += 1; }
                let mut a = 7u64 + (hi as u64) * 3;
                let mut b = 11u64 + (wi as u64) * 5;
                while found < curves_per_cell {
                    while !is_prime(p) { p += 4; }
                    let disc = (mul_mod(4, mul_mod(mul_mod(a, a, p), a, p), p) + mul_mod(27, mul_mod(b, b, p), p)) % p;
                    if disc != 0 {
                        let pt = find_point(a, b, p, 5 + (found as u64) * 13);
                        if let Some(r) = bsgs_order_cofactor(pt, a, p, h, bits) {
                            if let Pt::Aff(px, py) = pt {
                                local_curves.push((h, bits, p, a, b, r, px, py));
                                found += 1;
                                p += 2048 * h;
                                while p % 4 != 3 { p += 1; }
                                a += 2;
                                b += 3;
                                continue;
                            }
                        }
                    }
                    b += 1;
                    if b > 45 { b = 11; a += 1; p += 4; }
                }
            }
            local_curves
        }));
    }
    let mut curves = Vec::new();
    for fh in find_handles {
        curves.extend(fh.join().unwrap());
    }
    eprintln!("Certified {} fresh curves across h={{1,2,4,8}} x bits={{20,24,28,32}}.", curves.len());

    // Run 60 paired trials/curve x 4 eps across 8 worker chunks (polite CPU footprint)
    let n_workers = 8usize;
    let chunk_sz = (curves.len() + n_workers - 1) / n_workers;
    let mut handles = Vec::new();
    for w in 0..n_workers {
        let start = w * chunk_sz;
        let end = ((w + 1) * chunk_sz).min(curves.len());
        let slice: Vec<_> = (start..end).map(|i| (i, curves[i])).collect();
        handles.push(thread::spawn(move || {
            let mut rows = Vec::new();
            for (ci, (h, _bits, p, a, _b, r, px, py)) in slice {
                let n = h * r;
                let pt_p = Pt::Aff(px, py);
                let mut rng = Rng(0x2403_D0A5_CAFE_0001u64 ^ ((ci as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
                for tr in 0..trials_per_curve {
                    let k_true = 1 + (rng.next() % (n - 1));
                    let q = ec_mul(k_true, pt_p, a, p);
                    // Draw 4 uniform noise thresholds per (curve, trial) for monotone coupling across eps
                    let u_bits = [rng.next_f64(), rng.next_f64(), rng.next_f64(), rng.next_f64()];
                    for (ei, &eps) in eps_list.iter().enumerate() {
                        let mut flip = 0u8;
                        for bit in 0..4 {
                            if u_bits[bit] < eps { flip |= 1u8 << bit; }
                        }
                        let y_obs = ((k_true & 15) as u8) ^ flip;
                        let (k_rec_ph, ops_ph) = solve_bsc4_bsgs(pt_p, q, h, r, y_obs, eps, a, p);
                        assert_eq!(k_rec_ph, k_true);
                        assert_eq!(ec_mul(k_rec_ph, pt_p, a, p), q);
                        let (k_rec_naive, ops_naive) = if h == 1 {
                            (k_rec_ph, ops_ph)
                        } else {
                            let res = solve_bsc4_bsgs(pt_p, q, 1, n, y_obs, eps, a, p);
                            assert_eq!(res.0, k_true);
                            assert_eq!(ec_mul(res.0, pt_p, a, p), q);
                            res
                        };
                        assert_eq!(k_rec_naive, k_true);
                        rows.push((ci, tr, ei, k_true, y_obs, k_rec_ph, ops_ph, ops_naive));
                    }
                }
            }
            rows
        }));
    }

    let mut all_rows = Vec::new();
    for hnd in handles {
        all_rows.extend(hnd.join().unwrap());
    }
    all_rows.sort_unstable_by_key(|z| (z.0, z.1, z.2));

    let mut f = File::create("/home/rou/src/ecdlp/work/t2403/cofactor_dors_raw.json").unwrap();
    writeln!(f, "{{\"curves\":[").unwrap();
    for (i, &(h, bits, p, a, b, r, px, py)) in curves.iter().enumerate() {
        let comma = if i + 1 < curves.len() { "," } else { "" };
        writeln!(f, "  {{\"id\":\"CD{:02}\",\"h\":{},\"bits\":{},\"p\":{},\"a\":{},\"b\":{},\"r\":{},\"Px\":{},\"Py\":{}}}{}",
            i + 1, h, bits, p, a, b, r, px, py, comma).unwrap();
    }
    writeln!(f, "],\"rows\":[").unwrap();
    for (i, &(ci, tr, ei, k_true, y_obs, k_rec, ops_ph, ops_naive)) in all_rows.iter().enumerate() {
        let comma = if i + 1 < all_rows.len() { "," } else { "" };
        writeln!(f, "  [{},{},{},{},{},{},{},{}]{}",
            ci, tr, ei, k_true, y_obs, k_rec, ops_ph, ops_naive, comma).unwrap();
    }
    writeln!(f, "]}}").unwrap();
    println!("Wrote cofactor_dors_raw.json: {} curves, {} paired rows ({} total solves).",
        curves.len(), all_rows.len(), all_rows.len() * 2);
}
