// T-2019: fresh no-crate Rust one-limb microbenchmark.
// Compares p-2 Fermat inversion with standard (variable-time) binary
// extended-GCD inversion on three weight-2 pseudo-Mersenne primes and three
// dense general primes represented in one-limb Montgomery form, at k=32,44,52.
// Measures TSC ticks for mul, sqr, both inversions, affine batched steps for
// B in {1,2,4,8,16,32,64,128,256}, and Jacobian mixed add/double.
// Inversions are self-tested a*inv(a)=1 on edge and random inputs before timing.

use std::hint::black_box;
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(windows)]
mod pin {
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentThread() -> *mut core::ffi::c_void;
        fn SetThreadAffinityMask(h_thread: *mut core::ffi::c_void, mask: usize) -> usize;
    }
    pub fn to_cpu(cpu: usize) -> bool {
        unsafe {
            let h = GetCurrentThread();
            SetThreadAffinityMask(h, 1usize << cpu) != 0
        }
    }
}

#[inline(always)]
fn rdtsc() -> u64 {
    unsafe {
        core::arch::x86_64::_mm_lfence();
        let t = core::arch::x86_64::_rdtsc();
        core::arch::x86_64::_mm_lfence();
        t
    }
}

fn mul_mod_slow(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % (m as u128)) as u64
}
fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mul_mod_slow(r, a, m);
        }
        a = mul_mod_slow(a, a, m);
        e >>= 1;
    }
    r
}
fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for q in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % q == 0 {
            return n == q;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        if a % n == 0 {
            continue;
        }
        let mut x = pow_mod(a % n, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut cont = false;
        for _ in 0..s - 1 {
            x = mul_mod_slow(x, x, n);
            if x == n - 1 {
                cont = true;
                break;
            }
        }
        if !cont {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy)]
enum Fld {
    Pm { p: u64, k: u32, c: u64, mask: u64 },
    Mont { p: u64, nprime: u64, r2: u64 },
}

#[inline(always)]
fn modulus(f: &Fld) -> u64 {
    match *f {
        Fld::Pm { p, .. } => p,
        Fld::Mont { p, .. } => p,
    }
}
#[inline(always)]
fn csub(r: u64, p: u64) -> u64 {
    // branchless conditional subtraction: r < 2p < 2^64 for our fields
    let m = ((r >= p) as u64).wrapping_neg();
    r - (p & m)
}
#[inline(always)]
fn addm(a: u64, b: u64, p: u64) -> u64 {
    // a,b < p < 2^62, so a+b < 2^63 does not overflow u64
    csub(a.wrapping_add(b), p)
}
#[inline(always)]
fn subm(a: u64, b: u64, p: u64) -> u64 {
    let d = a.wrapping_sub(b);
    let m = ((a < b) as u64).wrapping_neg();
    d.wrapping_add(p & m)
}

// ---- pseudo-Mersenne field (p = 2^k - c, c = 2^a + 1) ----
// For all six primes C^2 < 2^k, so two folds followed by conditional
// subtractions reduce x*y < p^2 exactly (branchless, no data-dependent loop).
#[inline(always)]
fn pm_mul(f: &Fld, x: u64, y: u64) -> u64 {
    if let Fld::Pm { k, c, mask, p, .. } = *f {
        let t = (x as u128) * (y as u128);
        let hi1 = (t >> k) as u64;
        let lo1 = (t as u64) & mask;
        let x1 = (lo1 as u128) + (hi1 as u128) * (c as u128);
        let hi2 = (x1 >> k) as u64;
        let lo2 = (x1 as u64) & mask;
        let r = ((lo2 as u128) + (hi2 as u128) * (c as u128)) as u64;
        csub(csub(r, p), p)
    } else {
        unreachable!()
    }
}
#[inline(always)]
fn pm_sqr(f: &Fld, x: u64) -> u64 {
    pm_mul(f, x, x)
}

// ---- one-limb Montgomery field ----
#[inline(always)]
fn mont_red(f: &Fld, t: u128) -> u64 {
    if let Fld::Mont { p, nprime, .. } = *f {
        let m = (t as u64).wrapping_mul(nprime);
        let prod = (m as u128) * (p as u128);
        // p < 2^62: t + m*p < p^2 + p*2^64 < 2^128, no u128 overflow,
        // and the quotient is < 2p < 2^64.
        let sum = t.wrapping_add(prod);
        csub((sum >> 64) as u64, p)
    } else {
        unreachable!()
    }
}
#[inline(always)]
fn mont_mul(f: &Fld, x: u64, y: u64) -> u64 {
    mont_red(f, (x as u128) * (y as u128))
}
#[inline(always)]
fn mont_sqr(f: &Fld, x: u64) -> u64 {
    mont_red(f, (x as u128) * (x as u128))
}
#[inline(always)]
fn to_mont(f: &Fld, x: u64) -> u64 {
    if let Fld::Mont { r2, .. } = *f {
        mont_red(f, (x as u128) * (r2 as u128))
    } else {
        unreachable!()
    }
}
#[inline(always)]
fn from_mont(f: &Fld, x: u64) -> u64 {
    mont_red(f, x as u128)
}
fn make_mont(p: u64) -> Fld {
    let mut x = p;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(x)));
    }
    let nprime = x.wrapping_neg();
    let mut r2 = ((1u128 << 64) % (p as u128)) as u64;
    for _ in 0..64 {
        r2 = addm(r2, r2, p);
    }
    Fld::Mont { p, nprime, r2 }
}

#[inline(always)]
fn fmul(f: &Fld, x: u64, y: u64) -> u64 {
    match f {
        Fld::Pm { .. } => pm_mul(f, x, y),
        Fld::Mont { .. } => mont_mul(f, x, y),
    }
}
#[inline(always)]
fn fsqr(f: &Fld, x: u64) -> u64 {
    match f {
        Fld::Pm { .. } => pm_sqr(f, x),
        Fld::Mont { .. } => mont_sqr(f, x),
    }
}

// ---- Fermat inversion a^(p-2): (k-1) squarings + (popcount(p-2)-1) multiplications ----
fn inv_fermat(f: &Fld, a: u64) -> u64 {
    let p = modulus(f);
    let e = p - 2;
    let top = 63 - e.leading_zeros();
    let mut r = a;
    for i in (0..top).rev() {
        r = fsqr(f, r);
        if (e >> i) & 1 == 1 {
            r = fmul(f, r, a);
        }
    }
    r
}

// ---- standard binary extended GCD, variable-time (data-dependent branches) ----
// Invariant: x1*a == u (mod p), x2*a == v (mod p), u*v nonzero, p odd.
fn inv_bin_mod(a: u64, p: u64) -> u64 {
    let mut u = a;
    let mut v = p;
    let mut x1 = 1u64;
    let mut x2 = 0u64;
    while u != 1 && v != 1 {
        while u & 1 == 0 {
            u >>= 1;
            if x1 & 1 == 0 {
                x1 >>= 1;
            } else {
                x1 = (x1 + p) >> 1;
            }
        }
        while v & 1 == 0 {
            v >>= 1;
            if x2 & 1 == 0 {
                x2 >>= 1;
            } else {
                x2 = (x2 + p) >> 1;
            }
        }
        if u >= v {
            u -= v;
            x1 = if x1 >= x2 { x1 - x2 } else { x1 + p - x2 };
        } else {
            v -= u;
            x2 = if x2 >= x1 { x2 - x1 } else { x2 + p - x1 };
        }
    }
    if u == 1 { x1 } else { x2 }
}
fn inv_bin(f: &Fld, a: u64) -> u64 {
    match *f {
        Fld::Pm { p, .. } => inv_bin_mod(a, p),
        // Montgomery form vR -> from_mont gives v -> inverse v^-1 -> to_mont gives v^-1 R.
        Fld::Mont { p, .. } => to_mont(f, inv_bin_mod(from_mont(f, a), p)),
    }
}

fn rand64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

// ---- statistics over repeats ----
struct Stat {
    med: f64,
    mean: f64,
    min: f64,
    max: f64,
    sd: f64,
}
fn stats(v: &[f64]) -> Stat {
    let mut s = v.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = s.len();
    let med = if n % 2 == 1 {
        s[n / 2]
    } else {
        0.5 * (s[n / 2 - 1] + s[n / 2])
    };
    let mean = s.iter().sum::<f64>() / n as f64;
    let var = s.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (n as f64 - 1.0);
    Stat { med, mean, min: s[0], max: s[n - 1], sd: var.sqrt() }
}
fn st5(s: &Stat) -> String {
    format!("{:.4},{:.4},{:.4},{:.4},{:.4}", s.med, s.mean, s.min, s.max, s.sd)
}

// Dependent-chain timing (latency of one operation on the critical path).
// No black_box inside the timed loop, matching the serial dependency used
// inside Fermat inversion; the final state is black_boxed after each repeat.
fn time_chain<F: FnMut(u64) -> u64>(reps: usize, iters: usize, init: u64, mut f: F) -> Stat {
    let mut x = init;
    for _ in 0..500 {
        x = black_box(f(black_box(x)));
    }
    let mut samples = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = rdtsc();
        for _ in 0..iters {
            x = f(x);
        }
        let end = rdtsc();
        samples.push((end - start) as f64 / iters as f64);
    }
    black_box(x);
    stats(&samples)
}
fn time_chain3<F: FnMut((u64, u64, u64)) -> (u64, u64, u64)>(
    reps: usize,
    iters: usize,
    init: (u64, u64, u64),
    mut f: F,
) -> Stat {
    let mut x = init;
    for _ in 0..200 {
        x = black_box(f(black_box(x)));
    }
    let mut samples = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = rdtsc();
        for _ in 0..iters {
            x = f(x);
        }
        let end = rdtsc();
        samples.push((end - start) as f64 / iters as f64);
    }
    black_box(x);
    stats(&samples)
}
// Inversion timing as a serial dependent stream of pseudorandom inputs:
// x_{n+1} = inv(x_n + seed). Each input depends on the previous output, so
// successive inversions cannot overlap, while the input sequence stays
// unpredictable to the branch predictor (exposing variable-time binary GCD
// misprediction cost). Each of the 61 repeats starts from a different ring
// element, so the reported spread reflects input dependence plus machine noise.
fn time_inv_chain<F: FnMut(u64) -> u64>(
    reps: usize,
    iters: usize,
    ring: &[u64],
    p: u64,
    seed: u64,
    mut f: F,
) -> Stat {
    let n = ring.len();
    assert!(n.is_power_of_two() && n >= 1024);
    let mask = n - 1;
    let mut samples = Vec::with_capacity(reps);
    for r in 0..reps {
        let mut x = ring[(r.wrapping_mul(67).wrapping_add(11)) & mask];
        for _ in 0..20 {
            let inp = addm(x, seed, p);
            let inp = if inp == 0 { 1 } else { inp };
            x = black_box(f(inp));
        }
        let mut acc = 0u64;
        let start = rdtsc();
        for _ in 0..iters {
            let inp = addm(x, seed, p);
            let inp = if inp == 0 { 1 } else { inp };
            x = f(inp);
            acc ^= x;
        }
        let end = rdtsc();
        black_box((x, acc));
        samples.push((end - start) as f64 / iters as f64);
    }
    stats(&samples)
}

// Measures one batched-affine step per element: batch inversion (1I + 3(B-1)M)
// plus per-element 2M+1S, directly for the requested B.
fn batch_affine(
    f: &Fld,
    invkind: u8,
    vals: &mut [u64],
    extra: &mut [u64],
    one: u64,
    iters: usize,
    reps: usize,
) -> Stat {
    let b = vals.len();
    let p = modulus(f);
    let mut tmps = vec![0u64; b];
    let mut pref = vec![1u64; b + 1];
    let mut ops = |vals: &mut [u64], extra: &mut [u64]| -> u64 {
        // prefix products: b-1 mults
        pref[1] = vals[0];
        for i in 1..b {
            pref[i + 1] = fmul(f, pref[i], vals[i]);
        }
        // one inversion of the total product
        let mut acc = if invkind == 0 {
            inv_fermat(f, pref[b])
        } else {
            inv_bin(f, pref[b])
        };
        // back-substitution: 2(b-1) mults
        for i in (1..b).rev() {
            tmps[i] = fmul(f, acc, pref[i]);
            acc = fmul(f, acc, vals[i]);
        }
        tmps[0] = acc;
        // per-element 2M + 1S (affine step core); then advance each element by
        // one field addition so successive batches depend on the previous batch
        // (as in a real affine walk) and the GCD inversion input is not constant.
        let mut x = 0u64;
        for i in 0..b {
            let m1 = fmul(f, vals[i], extra[i]);
            let s1 = fsqr(f, m1);
            let m2 = fmul(f, s1, tmps[i]);
            x ^= m2;
            // Advance each element by the inverse computed in this batch: the
            // next batch therefore depends on this batch's inversion result, as
            // in a real affine walk, so successive inversions cannot overlap.
            let mut nv = addm(vals[i], tmps[i], p);
            if nv == 0 {
                nv = one;
            }
            vals[i] = nv;
        }
        x ^ tmps[0] ^ pref[b] ^ vals[0]
    };
    let mut acc = 0u64;
    for _ in 0..50 {
        acc ^= black_box(ops(&mut vals[..], &mut extra[..]));
    }
    let mut samples = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = rdtsc();
        for _ in 0..iters {
            acc ^= black_box(ops(&mut vals[..], &mut extra[..]));
        }
        let end = rdtsc();
        samples.push((end - start) as f64 / (iters as f64 * b as f64));
    }
    black_box(acc);
    stats(&samples)
}

// ---- Jacobian formulas (complete for general input points, timing uses residues) ----
#[inline(always)]
fn f2(f: &Fld, x: u64) -> u64 {
    let p = modulus(f);
    addm(x, x, p)
}
#[inline(always)]
fn f3(f: &Fld, x: u64) -> u64 {
    let p = modulus(f);
    addm(addm(x, x, p), x, p)
}
#[inline(always)]
fn f4(f: &Fld, x: u64) -> u64 {
    let p = modulus(f);
    let d = addm(x, x, p);
    addm(d, d, p)
}
#[inline(always)]
fn f8(f: &Fld, x: u64) -> u64 {
    let p = modulus(f);
    let d = f4(f, x);
    addm(d, d, p)
}

// Mixed Jacobian+affine addition, madd-2007-bl: 7M + 4S.
fn jac_madd(f: &Fld, x1: u64, y1: u64, z1: u64, x2: u64, y2: u64) -> (u64, u64, u64) {
    let p = modulus(f);
    let z1z1 = fsqr(f, z1);
    let u2 = fmul(f, x2, z1z1);
    let s2 = fmul(f, fmul(f, y2, z1), z1z1);
    let h = subm(u2, x1, p);
    let hh = fsqr(f, h);
    let i = f4(f, hh);
    let j = fmul(f, h, i);
    let r = f2(f, subm(s2, y1, p));
    let v = fmul(f, x1, i);
    let x3 = subm(subm(fsqr(f, r), j, p), f2(f, v), p);
    let y3 = subm(fmul(f, r, subm(v, x3, p)), f2(f, fmul(f, y1, j)), p);
    let z3 = subm(subm(fsqr(f, addm(z1, h, p)), z1z1, p), hh, p);
    (x3, y3, z3)
}

// Jacobian doubling with general curve parameter a, dbl-2007-bl: 2M + 8S.
fn jac_dbl(f: &Fld, x1: u64, y1: u64, z1: u64, a: u64) -> (u64, u64, u64) {
    let p = modulus(f);
    let xx = fsqr(f, x1);
    let yy = fsqr(f, y1);
    let yyyy = fsqr(f, yy);
    let zz = fsqr(f, z1);
    let t0 = fsqr(f, addm(x1, yy, p));
    let s = f2(f, subm(subm(t0, xx, p), yyyy, p));
    let zzzz = fsqr(f, zz);
    let m = addm(f3(f, xx), fmul(f, a, zzzz), p);
    let t = subm(fsqr(f, m), f2(f, s), p);
    let x3 = t;
    let y3 = subm(fmul(f, m, subm(s, x3, p)), f8(f, yyyy), p);
    let z3 = subm(subm(fsqr(f, addm(y1, z1, p)), yy, p), zz, p);
    (x3, y3, z3)
}

// Small-curve self-test of jac_dbl and jac_madd against affine formulas.
fn jac_selftest() {
    let p = 1009u64;
    let a = 3u64;
    let b = 5u64;
    let f = make_mont(p);
    let mut pts: Vec<(u64, u64)> = Vec::new();
    for x in 0..p {
        let rhs = (x * x % p * x % p + a * x % p + b) % p;
        if let Some(y) = (0..p).find(|&y| y * y % p == rhs) {
            pts.push((x, y));
            if pts.len() >= 2 {
                break;
            }
        }
    }
    assert!(pts.len() >= 2, "no test points");
    let (x1, y1) = pts[0];
    let (x2, y2) = pts[1];
    let inv_mod = |z: u64| pow_mod(z % p, p - 2, p);
    // affine reference double
    let lam_d = (3 * x1 * x1 + a) % p * inv_mod(2 * y1) % p;
    let xd = (lam_d * lam_d + p - 2 * x1 % p) % p;
    let yd = (lam_d * ((x1 + p - xd) % p) + p - y1) % p;
    // affine reference add (skip if x1==x2)
    assert!(x1 != x2, "test points share x");
    let lam_a = ((y2 + p - y1) % p) * inv_mod((x2 + p - x1) % p) % p;
    let xa = (lam_a * lam_a % p + p - x1 + p - x2) % p;
    let ya = (lam_a * ((x1 + p - xa) % p) + p - y1) % p;
    let inv_zm = |z: u64| {
        let zn = from_mont(&f, z);
        let zi = inv_mod(zn);
        let z2 = zi * zi % p;
        let z3 = z2 * zi % p;
        (z2, z3)
    };
    let (zd_x, yd_y, zd_z) = jac_dbl(&f, to_mont(&f, x1), to_mont(&f, y1), to_mont(&f, 1), to_mont(&f, a));
    let (z2, z3) = inv_zm(zd_z);
    let gx = from_mont(&f, zd_x) * z2 % p;
    let gy = from_mont(&f, yd_y) * z3 % p;
    assert_eq!((gx, gy), (xd, yd), "jac_dbl self-test failed");
    let (xa_x, ya_y, xa_z) = jac_madd(
        &f,
        to_mont(&f, x1),
        to_mont(&f, y1),
        to_mont(&f, 1),
        to_mont(&f, x2),
        to_mont(&f, y2),
    );
    let (z2, z3) = inv_zm(xa_z);
    let gx = from_mont(&f, xa_x) * z2 % p;
    let gy = from_mont(&f, ya_y) * z3 % p;
    assert_eq!((gx, gy), (xa, ya), "jac_madd self-test failed");
    eprintln!("jacobian self-test ok on y^2=x^3+3x+5 mod {}", p);
}

fn main() {
    if let Some(cpu) = std::env::args().nth(1).and_then(|s| s.parse::<usize>().ok()) {
        #[cfg(windows)]
        {
            let ok = pin::to_cpu(cpu);
            eprintln!("pin cpu {} ok={}", cpu, ok);
            assert!(ok, "SetThreadAffinityMask failed");
        }
    }
    jac_selftest();
    let ts = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos() as u64;
    // (name, k, p, pm_a with 0 selecting dense Montgomery prime)
    let specs: Vec<(String, u32, u64, u32)> = vec![
        ("pm_k32_5".into(), 32, 4294967291u64, 2),
        ("mont_general_32".into(), 32, 2654435789u64, 0),
        ("pm_k44_17".into(), 44, 17592186044399u64, 4),
        ("mont_general_44".into(), 44, 10872568911929u64, 0),
        ("pm_k52_524289".into(), 52, 4503599626846207u64, 19),
        ("mont_general_52".into(), 52, 2783377641436387u64, 0),
    ];
    let reps = 61usize;
    let bs: Vec<usize> = vec![1, 2, 4, 8, 16, 32, 64, 128, 256];
    let mut out_fields: Vec<String> = Vec::new();
    let mut out_batch: Vec<String> = Vec::new();
    for (name, k, p, pm_a) in specs {
        assert!(is_prime(p), "not prime {}", p);
        assert_eq!(64 - p.leading_zeros(), k, "bit length");
        let c_out;
        let f = if pm_a > 0 {
            let c = (1u64 << pm_a) + 1;
            assert_eq!(p, (1u64 << k) - c, "pm relation");
            assert_eq!(c.count_ones(), 2, "weight-2 c");
            assert!(c * c < (1u64 << k), "two-fold reduction requires C^2 < 2^k");
            c_out = c;
            Fld::Pm { p, k, c, mask: (1u64 << k) - 1 }
        } else {
            c_out = 0u64;
            make_mont(p)
        };
        let is_pm = pm_a > 0;
        let alpha = (k as u64 - 1) + ((p - 2).count_ones() as u64 - 1);
        let conv = |x: u64| if is_pm { x } else { to_mont(&f, x) };
        // Self-test both inversions on edges {1,2,p-1} and 20 random inputs.
        let mut st = ts ^ p.wrapping_mul(0x9E3779B97F4A7C15);
        let mut testvals = vec![1u64, 2, p - 1];
        for _ in 0..20 {
            testvals.push(1 + rand64(&mut st) % (p - 1));
        }
        for &v in &testvals {
            let mv = conv(v);
            let ivf = inv_fermat(&f, mv);
            let ivg = inv_bin(&f, mv);
            assert_eq!(fmul(&f, mv, ivf), conv(1), "{} fermat inverse failed for {}", name, v);
            assert_eq!(fmul(&f, mv, ivg), conv(1), "{} gcd inverse failed for {}", name, v);
        }
        let ring_len = 4096usize;
        let mut vv = Vec::with_capacity(1024);
        let mut ee = Vec::with_capacity(1024);
        for _ in 0..1024 {
            vv.push(conv(1 + rand64(&mut st) % (p - 1)));
            ee.push(conv(1 + rand64(&mut st) % (p - 1)));
        }
        let mut ring = Vec::with_capacity(ring_len);
        for _ in 0..ring_len {
            ring.push(conv(1 + rand64(&mut st) % (p - 1)));
        }
        // Serial dependent chains measure latency-consistent operation costs
        // (matching the serial dependency inside Fermat inversion and S-02532).
        let seed_m = ee[0];
        let mul_st = time_chain(reps, 20000, vv[0], |x| fmul(&f, x, seed_m));
        let sqr_st = time_chain(reps, 20000, vv[1], |x| fsqr(&f, x));
        // Both inversions are timed on serial pseudorandom streams from ring starts.
        let seed_inv = ee[2];
        let iferm_st = time_inv_chain(reps, 1000, &ring, p, seed_inv, |x| inv_fermat(&f, x));
        let igcd_st = time_inv_chain(reps, 1000, &ring, p, seed_inv, |x| inv_bin(&f, x));
        // Serial Jacobian chains: each point feeds the next operation.
        let (x2m, y2m) = (vv[7], ee[8]);
        let madd_st = time_chain3(reps, 5000, (vv[4], ee[5], vv[6]), |(x, y, z)| {
            jac_madd(&f, x, y, z, x2m, y2m)
        });
        let a_field = conv(3);
        let dbl_st = time_chain3(reps, 5000, (vv[9], ee[10], vv[11]), |(x, y, z)| {
            jac_dbl(&f, x, y, z, a_field)
        });
        out_fields.push([
            name.to_string(),
            k.to_string(),
            p.to_string(),
            c_out.to_string(),
            alpha.to_string(),
            st5(&mul_st),
            st5(&sqr_st),
            st5(&iferm_st),
            st5(&igcd_st),
            st5(&madd_st),
            st5(&dbl_st),
        ]
        .join(","));
        for invkind in 0..2u8 {
            let invname = if invkind == 0 { "fermat" } else { "gcd" };
            for &b in &bs {
                let iters = std::cmp::max(3, 2000 / b);
                let st = batch_affine(&f, invkind, &mut vv[..b], &mut ee[..b], conv(1), iters, reps);
                out_batch.push(format!("{},{},{},{},{}", name, invname, b, invkind, st5(&st)));
            }
        }
        eprintln!("done {}", name);
    }
    println!("#FIELDS");
    println!("field,k,p,c,alpha_fermat,mul_med,mul_mean,mul_min,mul_max,mul_sd,sqr_med,sqr_mean,sqr_min,sqr_max,sqr_sd,iferm_med,iferm_mean,iferm_min,iferm_max,iferm_sd,igcd_med,igcd_mean,igcd_min,igcd_max,igcd_sd,madd_med,madd_mean,madd_min,madd_max,madd_sd,dbl_med,dbl_mean,dbl_min,dbl_max,dbl_sd");
    for l in out_fields {
        println!("{}", l);
    }
    println!("#BATCH");
    println!("field,inv,B,invcode,aff_med,aff_mean,aff_min,aff_max,aff_sd");
    for l in out_batch {
        println!("{}", l);
    }
}
