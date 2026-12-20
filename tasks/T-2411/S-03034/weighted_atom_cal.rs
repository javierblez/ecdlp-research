// Fresh independent Rust calibration engine for T-2411 (T-0001:R63):
// Certifies 16 fresh prime-order short-Weierstrass curves (4 per width: 20, 24, 28, 32 bits)
// with exact full group order #E(F_p) = r (Hasse uniqueness r^2 > 16*p).
// For m in {2, 4, 8}, nonincreasing exact Zipf-like masses summing to P_atom = 0.60 and declared
// positive abstract per-atom costs w_i, runs 200 seed-paired trials per (curve, m) (9,600 paired
// trials = 3,200 per m; 800 per (width, m) cell) comparing:
//   (1) Ratio-order (decreasing p_i / w_i) atom checking + residual Brent Pollard rho,
//   (2) Mass-only (decreasing p_i) atom checking + residual Brent Pollard rho (same residual run),
//   (3) Paired uniform-secret Brent Pollard rho on the same curve.
// Every recovered scalar is verified [k_rec]P == Q with zero capped rows.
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

fn bsgs_prime_order(pt: Pt, a: u64, p: u64, bits: u32) -> Option<u64> {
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
    let good: Vec<u64> = cands.into_iter().filter(|&r| {
        if r <= r_lo || r >= r_hi || !is_prime(r) { return false; }
        let diff = (r as i128) - ((p as i128) + 1);
        if diff * diff > 4 * (p as i128) { return false; }
        if (r as u128) * (r as u128) <= 16u128 * (p as u128) { return false; }
        true
    }).collect();
    if good.len() == 1 { Some(good[0]) } else { None }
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
        ((self.next() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// Brent Pollard rho (J = 32 jump table, uncapped — restarts only on degenerate db == 0)
// Counts strictly EC point additions in the walk.
fn pollard_rho_brent(g_pt: Pt, q_pt: Pt, r: u64, a: u64, p: u64, seed: u64) -> (u64, u64) {
    let mut rng = Rng(seed);
    let mut adds = 0u64;
    loop {
        let mut jp = [Pt::Inf; 32];
        let mut ju = [0u64; 32];
        let mut jv = [0u64; 32];
        for j in 0..32 {
            ju[j] = 1 + (rng.next() % (r - 1));
            jv[j] = 1 + (rng.next() % (r - 1));
            jp[j] = ec_add(ec_mul(ju[j], g_pt, a, p), ec_mul(jv[j], q_pt, a, p), a, p);
        }
        let step = |pt: Pt, ca: u64, cb: u64| -> (Pt, u64, u64) {
            let idx = match pt { Pt::Inf => 0, Pt::Aff(x, _) => (x as usize) & 31 };
            (ec_add(pt, jp[idx], a, p), (ca + ju[idx]) % r, (cb + jv[idx]) % r)
        };
        let s_a = 1 + (rng.next() % (r - 1));
        let s_b = 1 + (rng.next() % (r - 1));
        let start_pt = ec_add(ec_mul(s_a, g_pt, a, p), ec_mul(s_b, q_pt, a, p), a, p);
        let (mut tx, mut ta, mut tb) = (start_pt, s_a, s_b);
        let (mut hx, mut ha, mut hb) = (start_pt, s_a, s_b);
        let mut power = 1u64;
        let mut lam = 0u64;
        loop {
            if lam == power {
                tx = hx; ta = ha; tb = hb;
                power <<= 1;
                lam = 0;
            }
            let nxt = step(hx, ha, hb);
            hx = nxt.0; ha = nxt.1; hb = nxt.2;
            adds += 1;
            lam += 1;
            if hx == tx {
                let da = (ta + r - ha) % r;
                let db = (hb + r - tb) % r;
                if db != 0 {
                    let x_rec = mul_mod(da, inv_mod_prime(db, r), r);
                    if ec_mul(x_rec, g_pt, a, p) == q_pt {
                        return (x_rec, adds);
                    }
                }
                break;
            }
        }
    }
}

struct RegimeSpec {
    m: usize,
    // Exact rational Zipf-like masses summing to 3/5 = 0.60: p_i = num_i / den
    mass_nums: &'static [u64],
    mass_den: u64,
    // Declared positive abstract integer per-atom costs w_i
    costs: &'static [u64],
    // Ratio order (decreasing p_i / w_i)
    ratio_order: &'static [usize],
}

const REGIMES: &[RegimeSpec] = &[
    // m=2: H_2 = 3/2, p = [2/5, 1/5] = [2, 1]/5; w = [50, 10] -> p/w = [0.008, 0.020] -> ratio_order = [1, 0]
    RegimeSpec {
        m: 2,
        mass_nums: &[2, 1],
        mass_den: 5,
        costs: &[50, 10],
        ratio_order: &[1, 0],
    },
    // m=4: H_4 = 25/12, p = [36, 18, 12, 9]/125; w = [80, 30, 12, 6] -> p/w = [0.0036, 0.0048, 0.0080, 0.0120] -> [3, 2, 1, 0]
    RegimeSpec {
        m: 4,
        mass_nums: &[36, 18, 12, 9],
        mass_den: 125,
        costs: &[80, 30, 12, 6],
        ratio_order: &[3, 2, 1, 0],
    },
    // m=8: H_8 = 761/280, p = [168*280/(761*280)...] = (3/5)*(840/(i+1))/2283 = [504, 252, 168, 126, 100.8...] -> multiply by 5:
    // Exact integer numerators: p_i = (3 * 840 / (i+1)) / (5 * 2283) = [2520, 1260, 840, 630, 504, 420, 360, 315] / 11415 (sum = 6849 = 3/5 * 11415!)
    // w = [120, 50, 36, 20, 12, 8, 5, 3] -> p/w prop to [21.0, 25.2, 23.33, 31.5, 42.0, 52.5, 72.0, 105.0] -> ratio_order = [7, 6, 5, 4, 3, 1, 2, 0]
    RegimeSpec {
        m: 8,
        mass_nums: &[2520, 1260, 840, 630, 504, 420, 360, 315],
        mass_den: 11415,
        costs: &[120, 50, 36, 20, 12, 8, 5, 3],
        ratio_order: &[7, 6, 5, 4, 3, 1, 2, 0],
    },
];

fn main() {
    let widths = [20u32, 24, 28, 32];
    let curves_per_width = 4usize; // 16 fresh prime-order curves (>= 12, 4 per width)
    let trials_per_curve_m = 200usize; // 200 paired trials per curve and m (800 per (width, m))

    // Certify 16 fresh prime-order curves across 4 threads
    let mut find_handles = Vec::new();
    for (wi, &bits) in widths.iter().enumerate() {
        find_handles.push(thread::spawn(move || {
            let mut local = Vec::new();
            let mut found = 0usize;
            let mut p = (1u64 << (bits - 1)) + (1u64 << (bits - 2)) + 2411 + (wi as u64) * 1999;
            while p % 4 != 3 { p += 1; }
            let mut a = 5u64 + (wi as u64) * 2;
            let mut b = 13u64 + (wi as u64) * 3;
            while found < curves_per_width {
                while !is_prime(p) { p += 4; }
                let disc = (mul_mod(4, mul_mod(mul_mod(a, a, p), a, p), p) + mul_mod(27, mul_mod(b, b, p), p)) % p;
                if disc != 0 {
                    let pt = find_point(a, b, p, 3 + (found as u64) * 11);
                    if let Some(r) = bsgs_prime_order(pt, a, p, bits) {
                        if let Pt::Aff(px, py) = pt {
                            local.push((bits, p, a, b, r, px, py));
                            found += 1;
                            p += 4096;
                            while p % 4 != 3 { p += 1; }
                            a += 2;
                            b += 5;
                            continue;
                        }
                    }
                }
                b += 1;
                if b > 50 { b = 13; a += 1; p += 4; }
            }
            local
        }));
    }
    let mut curves = Vec::new();
    for fh in find_handles { curves.extend(fh.join().unwrap()); }
    eprintln!("Certified {} fresh prime-order curves across 20/24/28/32 bits.", curves.len());

    // Run 8 worker chunks (2 curves per thread) across all 3 m in {2, 4, 8}
    let mut handles = Vec::new();
    for chunk in 0..8 {
        let slice: Vec<_> = (chunk*2..chunk*2+2).map(|ci| (ci, curves[ci])).collect();
        handles.push(thread::spawn(move || {
            let mut rows = Vec::new();
            for (ci, (_bits, p, a, _b, r, px, py)) in slice {
                let pt_p = Pt::Aff(px, py);
                // Deterministic 8 distinct known atoms per curve
                let mut atom_rng = Rng(0x2411_A70C_0001u64 ^ ((ci as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
                let mut atoms = Vec::with_capacity(8);
                while atoms.len() < 8 {
                    let cand = 1 + (atom_rng.next() % (r - 1));
                    if !atoms.contains(&cand) { atoms.push(cand); }
                }
                let atom_pts: Vec<Pt> = atoms.iter().map(|&k| ec_mul(k, pt_p, a, p)).collect();

                for (mi, reg) in REGIMES.iter().enumerate() {
                    let mut rng = Rng(0x2411_5EED_0000u64 ^ ((ci as u64 * 17 + mi as u64 + 1).wrapping_mul(0xbf58476d1ce4e5b9)));
                    let w_tot: u64 = reg.costs.iter().sum();
                    for tr in 0..trials_per_curve_m {
                        // Draw exact rational regime outcome: integer u in [0, mass_den)
                        let u_draw = rng.next() % reg.mass_den;
                        let mut acc_num = 0u64;
                        let mut hit_atom: i8 = -1;
                        for j in 0..reg.m {
                            acc_num += reg.mass_nums[j];
                            if u_draw < acc_num {
                                hit_atom = j as i8;
                                break;
                            }
                        }
                        // Draw paired uniform tail secret (outside atoms[0..m])
                        let mut k_tail = 1 + (rng.next() % (r - 1));
                        while atoms[..reg.m].contains(&k_tail) {
                            k_tail = 1 + (rng.next() % (r - 1));
                        }
                        let k_true = if hit_atom >= 0 { atoms[hit_atom as usize] } else { k_tail };
                        let q_pt = ec_mul(k_true, pt_p, a, p);

                        // 1. Ratio-order checking
                        let mut atom_cost_ratio = 0u64;
                        let mut rec_ratio = 0u64;
                        let mut found_r = false;
                        for &idx in reg.ratio_order {
                            atom_cost_ratio += reg.costs[idx];
                            if q_pt == atom_pts[idx] {
                                rec_ratio = atoms[idx];
                                found_r = true;
                                break;
                            }
                        }
                        // 2. Mass-only checking (0, 1, ..., m-1)
                        let mut atom_cost_mass = 0u64;
                        let mut rec_mass = 0u64;
                        let mut found_m = false;
                        for idx in 0..reg.m {
                            atom_cost_mass += reg.costs[idx];
                            if q_pt == atom_pts[idx] {
                                rec_mass = atoms[idx];
                                found_m = true;
                                break;
                            }
                        }
                        assert_eq!(found_r, found_m);

                        // Run seed-paired Brent Pollard rho on the EXACT SAME target Q = [k_true]P!
                        // On atom trials, ratio/mass solvers stop without calling rho (tail_rho_adds = 0),
                        // while the paired uniform-rho baseline solves Q = [k_true]P via Brent rho.
                        // On tail trials, all three share the exact same Brent rho run on Q = [k_true]P!
                        let rho_seed = 0x2411_7A11u64 ^ ((ci as u64) << 24) ^ ((mi as u64) << 16) ^ (tr as u64);
                        let (x_unif, unif_rho_adds) = pollard_rho_brent(pt_p, q_pt, r, a, p, rho_seed);
                        assert_eq!(x_unif, k_true);
                        assert_eq!(ec_mul(x_unif, pt_p, a, p), q_pt);

                        let tail_rho_adds = if found_r {
                            assert_eq!(rec_ratio, k_true);
                            assert_eq!(rec_mass, k_true);
                            0u64
                        } else {
                            assert_eq!(atom_cost_ratio, w_tot);
                            assert_eq!(atom_cost_mass, w_tot);
                            unif_rho_adds
                        };

                        rows.push((ci, mi, tr, hit_atom, k_true, atom_cost_ratio, atom_cost_mass, tail_rho_adds, x_unif, unif_rho_adds));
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

    // Recompute curve atoms deterministically to store in JSON header
    let mut curve_atoms = Vec::new();
    for (ci, &(_bits, _p, _a, _b, r, _px, _py)) in curves.iter().enumerate() {
        let mut atom_rng = Rng(0x2411_A70C_0001u64 ^ ((ci as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
        let mut atoms = Vec::with_capacity(8);
        while atoms.len() < 8 {
            let cand = 1 + (atom_rng.next() % (r - 1));
            if !atoms.contains(&cand) { atoms.push(cand); }
        }
        curve_atoms.push(atoms);
    }

    let mut f = File::create("/home/rou/src/ecdlp/work/t2411/t2411_raw.json").unwrap();
    writeln!(f, "{{\"curves\":[").unwrap();
    for (i, &(bits, p, a, b, r, px, py)) in curves.iter().enumerate() {
        let comma = if i + 1 < curves.len() { "," } else { "" };
        writeln!(f, "  {{\"id\":\"WA{:02}\",\"bits\":{},\"p\":{},\"a\":{},\"b\":{},\"r\":{},\"Px\":{},\"Py\":{},\"atoms\":{:?}}}{}",
            i + 1, bits, p, a, b, r, px, py, curve_atoms[i], comma).unwrap();
    }
    writeln!(f, "],\"rows\":[").unwrap();
    for (i, &(ci, mi, tr, hit, k_true, cr, cm, r_tail, k_unif, r_unif)) in all_rows.iter().enumerate() {
        let comma = if i + 1 < all_rows.len() { "," } else { "" };
        writeln!(f, "  [{},{},{},{},{},{},{},{},{},{}]{}",
            ci, mi, tr, hit, k_true, cr, cm, r_tail, k_unif, r_unif, comma).unwrap();
    }
    writeln!(f, "]}}").unwrap();
    println!("Wrote t2411_raw.json: {} curves, {} paired rows.", curves.len(), all_rows.len());
}
