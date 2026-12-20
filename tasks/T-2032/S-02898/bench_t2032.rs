//! Fresh dependency-free Rust benchmark harness for T-2032.
//! Compares compile-time-specialized weight-2 pseudo-Mersenne (p = 2^k - 2^a - 1)
//! vs equal-bit-length dense CIOS/SOS Montgomery across 3, 4, 5, and 6 limbs
//! (k in {129, 160, 192, 224, 256, 257, 320, 384}), with naive-reference self-tests,
//! Jacobian mixed-add/double checks, and pinned-CPU lfence+rdtsc alternating repeats.
//!
//! Build: rustc --edition 2021 -O -C target-cpu=native bench_t2032.rs -o bench_t2032
//! Run:   taskset -c 0 ./bench_t2032 moduli_t2032.txt 61 > rows_t2032.tsv

use std::arch::x86_64::{_mm_lfence, _rdtsc};
use std::env;
use std::fs;
use std::hint::black_box;

const MUL_ITERS: usize = 2000;
const SQR_ITERS: usize = 2000;
const INV_ITERS: usize = 16;
const MADD_ITERS: usize = 200;
const DBL_ITERS: usize = 200;

#[inline(always)]
fn rdtsc_ordered() -> u64 {
    unsafe {
        _mm_lfence();
        let t = _rdtsc();
        _mm_lfence();
        t
    }
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[inline(always)]
fn cmp_ge<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let mut i = N;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

#[inline(always)]
fn sub_assign<const N: usize>(a: &mut [u64; N], b: &[u64; N]) -> bool {
    let mut borrow: u64 = 0;
    let mut i = 0;
    while i < N {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        a[i] = d2;
        borrow = (b1 as u64) + (b2 as u64);
        i += 1;
    }
    borrow != 0
}

#[inline(always)]
fn add_assign<const N: usize>(a: &mut [u64; N], b: &[u64; N]) -> bool {
    let mut carry: u64 = 0;
    let mut i = 0;
    while i < N {
        let (s1, c1) = a[i].overflowing_add(b[i]);
        let (s2, c2) = s1.overflowing_add(carry);
        a[i] = s2;
        carry = (c1 as u64) + (c2 as u64);
        i += 1;
    }
    carry != 0
}

#[inline(always)]
fn add_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let mut r = *a;
    let c = add_assign(&mut r, b);
    if c || cmp_ge(&r, p) {
        sub_assign(&mut r, p);
    }
    r
}

#[inline(always)]
fn sub_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let mut r = *a;
    if sub_assign(&mut r, b) {
        add_assign(&mut r, p);
    }
    r
}

#[inline(always)]
fn dbl_mod<const N: usize>(a: &[u64; N], p: &[u64; N]) -> [u64; N] {
    add_mod(a, a, p)
}

/* ---------- Independent Naive Reference (Bit-by-Bit Shift-and-Add) ---------- */

fn naive_mul_mod<const N: usize>(a: &[u64; N], b: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let mut acc = [0u64; N];
    let mut limb = N;
    while limb > 0 {
        limb -= 1;
        let word = b[limb];
        let mut bit = 64;
        while bit > 0 {
            bit -= 1;
            acc = dbl_mod(&acc, p);
            if ((word >> bit) & 1) != 0 {
                acc = add_mod(&acc, a, p);
            }
        }
    }
    acc
}

fn naive_pow_mod<const N: usize>(base: &[u64; N], exp: &[u64; N], p: &[u64; N]) -> [u64; N] {
    let mut res = [0u64; N];
    res[0] = 1;
    let mut limb = N;
    while limb > 0 {
        limb -= 1;
        let word = exp[limb];
        let mut bit = 64;
        while bit > 0 {
            bit -= 1;
            res = naive_mul_mod(&res, &res, p);
            if ((word >> bit) & 1) != 0 {
                res = naive_mul_mod(&res, base, p);
            }
        }
    }
    res
}

/* ---------- Full 2N-Limb Schoolbook Mul & Symmetric Sqr ---------- */

#[inline(always)]
fn mul_2n<const N: usize, const N2: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N2] {
    let mut t = [0u64; N2];
    let mut i = 0;
    while i < N {
        let ai = a[i] as u128;
        let mut carry: u128 = 0;
        let mut j = 0;
        while j < N {
            let v = (t[i + j] as u128) + ai * (b[j] as u128) + carry;
            t[i + j] = v as u64;
            carry = v >> 64;
            j += 1;
        }
        t[i + N] = carry as u64;
        i += 1;
    }
    t
}

#[inline(always)]
fn sqr_2n<const N: usize, const N2: usize>(a: &[u64; N]) -> [u64; N2] {
    let mut t = [0u64; N2];
    let mut i = 0;
    while i < N {
        let ai = a[i] as u128;
        let mut carry: u128 = 0;
        let mut j = i + 1;
        while j < N {
            let v = (t[i + j] as u128) + ai * (a[j] as u128) + carry;
            t[i + j] = v as u64;
            carry = v >> 64;
            j += 1;
        }
        t[i + N] = carry as u64;
        i += 1;
    }
    let mut sh_carry: u64 = 0;
    let mut k = 0;
    while k < N2 {
        let next_c = t[k] >> 63;
        t[k] = (t[k] << 1) | sh_carry;
        sh_carry = next_c;
        k += 1;
    }
    let mut carry: u128 = 0;
    let mut d = 0;
    while d < N {
        let sq = (a[d] as u128) * (a[d] as u128);
        let lo = sq as u64;
        let hi = (sq >> 64) as u64;
        let v0 = (t[2 * d] as u128) + (lo as u128) + carry;
        t[2 * d] = v0 as u64;
        let v1 = (t[2 * d + 1] as u128) + (hi as u128) + (v0 >> 64);
        t[2 * d + 1] = v1 as u64;
        carry = v1 >> 64;
        d += 1;
    }
    t
}

/* ---------- Montgomery Arithmetic (CIOS Mul, Straight-Line SOS Sqr) ---------- */

fn compute_p_inv(p0: u64) -> u64 {
    let mut inv: u64 = 1;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(p0.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

struct MontCtx<const N: usize> {
    p: [u64; N],
    p_inv: u64,
    r_mod: [u64; N],
    r2: [u64; N],
    p_minus_2: [u64; N],
}

impl<const N: usize> MontCtx<N> {
    fn new(p: [u64; N]) -> Self {
        let p_inv = compute_p_inv(p[0]);
        let mut r_mod = [0u64; N];
        r_mod[0] = 1;
        for _ in 0..(64 * N) {
            r_mod = dbl_mod(&r_mod, &p);
        }
        let mut r2 = r_mod;
        for _ in 0..(64 * N) {
            r2 = dbl_mod(&r2, &p);
        }
        let mut p_minus_2 = p;
        let mut two = [0u64; N];
        two[0] = 2;
        sub_assign(&mut p_minus_2, &two);
        Self { p, p_inv, r_mod, r2, p_minus_2 }
    }

    #[inline(never)]
    fn mul(&self, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        let mut t = [0u64; N];
        let mut t_n: u64 = 0;
        let p = &self.p;
        let mut i = 0;
        while i < N {
            let ai = a[i] as u128;
            let mut c: u128 = 0;
            let mut j = 0;
            while j < N {
                let v = (t[j] as u128) + ai * (b[j] as u128) + c;
                t[j] = v as u64;
                c = v >> 64;
                j += 1;
            }
            let v_hi = (t_n as u128) + c;
            t_n = v_hi as u64;
            let t_n1 = (v_hi >> 64) as u64;

            let m = t[0].wrapping_mul(self.p_inv) as u128;
            let v0 = (t[0] as u128) + m * (p[0] as u128);
            let mut c2 = v0 >> 64;
            let mut j2 = 1;
            while j2 < N {
                let v = (t[j2] as u128) + m * (p[j2] as u128) + c2;
                t[j2 - 1] = v as u64;
                c2 = v >> 64;
                j2 += 1;
            }
            let vn = (t_n as u128) + c2;
            t[N - 1] = vn as u64;
            t_n = t_n1.wrapping_add((vn >> 64) as u64);
            i += 1;
        }
        if t_n != 0 || cmp_ge(&t, p) {
            sub_assign(&mut t, p);
        }
        t
    }

    #[inline(always)]
    fn reduce_2n<const N2: usize>(&self, mut t: [u64; N2]) -> [u64; N] {
        // Straight-line SOS reduction (zero inner carry-while branches!)
        let p = &self.p;
        let mut c_hi: u64 = 0;
        let mut i = 0;
        while i < N {
            let m = t[i].wrapping_mul(self.p_inv) as u128;
            let mut c: u128 = 0;
            let mut j = 0;
            while j < N {
                let v = (t[i + j] as u128) + m * (p[j] as u128) + c;
                t[i + j] = v as u64;
                c = v >> 64;
                j += 1;
            }
            // Add c + c_hi into t[i+N] (remembering overflow in c_hi for next step!)
            let v = (t[i + N] as u128) + c + (c_hi as u128);
            t[i + N] = v as u64;
            c_hi = (v >> 64) as u64;
            i += 1;
        }
        let mut r = [0u64; N];
        let mut idx = 0;
        while idx < N {
            r[idx] = t[N + idx];
            idx += 1;
        }
        if c_hi != 0 || cmp_ge(&r, p) {
            sub_assign(&mut r, p);
        }
        r
    }

    #[inline(never)]
    fn sqr<const N2: usize>(&self, a: &[u64; N]) -> [u64; N] {
        let t = sqr_2n::<N, N2>(a);
        self.reduce_2n::<N2>(t)
    }

    #[inline(always)]
    fn to_mont(&self, a: &[u64; N]) -> [u64; N] {
        self.mul(a, &self.r2)
    }

    #[inline(always)]
    fn from_mont(&self, a: &[u64; N]) -> [u64; N] {
        let mut one = [0u64; N];
        one[0] = 1;
        self.mul(a, &one)
    }

    fn inv<const N2: usize>(&self, a: &[u64; N]) -> [u64; N] {
        let mut res = self.r_mod;
        let mut limb = N;
        let mut started = false;
        while limb > 0 {
            limb -= 1;
            let word = self.p_minus_2[limb];
            let mut bit = 64;
            while bit > 0 {
                bit -= 1;
                if started {
                    res = self.sqr::<N2>(&res);
                }
                if ((word >> bit) & 1) != 0 {
                    res = self.mul(&res, a);
                    started = true;
                }
            }
        }
        res
    }
}

/* ---------- Compile-Time Specialized Weight-2 PM (p = 2^K - 2^A - 1) ---------- */

struct PmCtx<const N: usize, const N2: usize, const K: usize, const A: usize> {
    p: [u64; N],
    p_minus_2: [u64; N],
}

impl<const N: usize, const N2: usize, const K: usize, const A: usize> PmCtx<N, N2, K, A> {
    const REM: usize = K - 64 * (N - 1);
    const TOP_MASK: u64 = if Self::REM == 64 { u64::MAX } else { (1u64 << Self::REM) - 1 };
    const AW: usize = A / 64;
    const AB: usize = A % 64;

    fn new(p: [u64; N]) -> Self {
        let mut p_minus_2 = p;
        let mut two = [0u64; N];
        two[0] = 2;
        sub_assign(&mut p_minus_2, &two);
        Self { p, p_minus_2 }
    }

    /// One compile-time-unrolled fold step: replaces bits >= K with H + (H << A).
    #[inline(always)]
    fn fold_once(w: &mut [u64; N2]) {
        let mut h = [0u64; N];
        if Self::REM == 64 {
            let mut i = 0;
            while i < N {
                h[i] = w[N + i];
                w[N + i] = 0;
                i += 1;
            }
        } else {
            let sh_l = 64 - Self::REM;
            let mut i = 0;
            while i < N {
                let lo = w[N - 1 + i] >> Self::REM;
                let hi = if N + i < N2 { w[N + i] << sh_l } else { 0 };
                h[i] = lo | hi;
                i += 1;
            }
            w[N - 1] &= Self::TOP_MASK;
            let mut j = N;
            while j < N2 {
                w[j] = 0;
                j += 1;
            }
        }

        // w += h
        let mut carry: u128 = 0;
        let mut i = 0;
        while i < N {
            let v = (w[i] as u128) + (h[i] as u128) + carry;
            w[i] = v as u64;
            carry = v >> 64;
            i += 1;
        }
        let v_n = (w[N] as u128) + carry;
        w[N] = v_n as u64;
        // (No overflow past w[N] since w[N..N2] were cleared to 0!)

        // w += (h << A)
        let mut c2: u128 = 0;
        if Self::AB == 0 {
            let mut j = 0;
            while j < N {
                if Self::AW + j < N2 {
                    let v = (w[Self::AW + j] as u128) + (h[j] as u128) + c2;
                    w[Self::AW + j] = v as u64;
                    c2 = v >> 64;
                }
                j += 1;
            }
            if Self::AW + N < N2 {
                let v = (w[Self::AW + N] as u128) + c2;
                w[Self::AW + N] = v as u64;
            }
        } else {
            let sh_r = 64 - Self::AB;
            let mut prev: u64 = 0;
            let mut j = 0;
            while j < N {
                let shifted = (h[j] << Self::AB) | prev;
                prev = h[j] >> sh_r;
                if Self::AW + j < N2 {
                    let v = (w[Self::AW + j] as u128) + (shifted as u128) + c2;
                    w[Self::AW + j] = v as u64;
                    c2 = v >> 64;
                }
                j += 1;
            }
            if Self::AW + N < N2 {
                let v = (w[Self::AW + N] as u128) + (prev as u128) + c2;
                w[Self::AW + N] = v as u64;
                c2 = v >> 64;
            }
            if Self::AW + N + 1 < N2 {
                let v = (w[Self::AW + N + 1] as u128) + c2;
                w[Self::AW + N + 1] = v as u64;
            }
        }
    }

    #[inline(always)]
    fn fold_small_carry(r: &mut [u64; N], c: u64) {
        // Add c + (c << A) into r[0..N]
        if c == 0 {
            return;
        }
        let mut carry: u128 = c as u128;
        let mut i = 0;
        while i < N {
            let v = (r[i] as u128) + carry;
            r[i] = v as u64;
            carry = v >> 64;
            i += 1;
        }
        let lo = c << Self::AB;
        let hi = if Self::AB == 0 { 0 } else { c >> (64 - Self::AB) };
        let mut c2: u128 = lo as u128;
        let mut j = Self::AW;
        while j < N {
            let add_hi = if j == Self::AW + 1 { hi as u128 } else { 0 };
            let v = (r[j] as u128) + c2 + add_hi;
            r[j] = v as u64;
            c2 = v >> 64;
            j += 1;
        }
    }

    #[inline(always)]
    fn reduce_2n(&self, mut w: [u64; N2]) -> [u64; N] {
        // First fold is always needed on a 2K-bit product
        Self::fold_once(&mut w);
        if 2 * A + 2 <= K {
            // Compile-time fast path: 2 folds bring W < 2^(K+2) (ZERO loop!)
            Self::fold_once(&mut w);
            let mut r = [0u64; N];
            let mut i = 0;
            while i < N {
                r[i] = w[i];
                i += 1;
            }
            let c_top = if Self::REM == 64 {
                w[N]
            } else {
                let ct = (r[N - 1] >> Self::REM) | (w[N] << (64 - Self::REM));
                r[N - 1] &= Self::TOP_MASK;
                ct
            };
            if c_top != 0 {
                Self::fold_small_carry(&mut r, c_top);
            }
            if cmp_ge(&r, &self.p) {
                sub_assign(&mut r, &self.p);
            }
            if cmp_ge(&r, &self.p) {
                sub_assign(&mut r, &self.p);
            }
            return r;
        }

        // General path for A > (K-2)/2: repeat compile-time-unrolled fold_once until bits >= K are zero
        loop {
            let mut has_hi = (w[N - 1] & !Self::TOP_MASK) != 0;
            let mut idx = N;
            while idx < N2 {
                if w[idx] != 0 {
                    has_hi = true;
                    break;
                }
                idx += 1;
            }
            if !has_hi {
                break;
            }
            Self::fold_once(&mut w);
        }
        let mut r = [0u64; N];
        let mut i = 0;
        while i < N {
            r[i] = w[i];
            i += 1;
        }
        while cmp_ge(&r, &self.p) {
            sub_assign(&mut r, &self.p);
        }
        r
    }

    #[inline(never)]
    fn mul(&self, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        let t = mul_2n::<N, N2>(a, b);
        self.reduce_2n(t)
    }

    #[inline(never)]
    fn sqr(&self, a: &[u64; N]) -> [u64; N] {
        let t = sqr_2n::<N, N2>(a);
        self.reduce_2n(t)
    }

    fn inv(&self, a: &[u64; N]) -> [u64; N] {
        let mut res = [0u64; N];
        res[0] = 1;
        let mut limb = N;
        let mut started = false;
        while limb > 0 {
            limb -= 1;
            let word = self.p_minus_2[limb];
            let mut bit = 64;
            while bit > 0 {
                bit -= 1;
                if started {
                    res = self.sqr(&res);
                }
                if ((word >> bit) & 1) != 0 {
                    res = self.mul(&res, a);
                    started = true;
                }
            }
        }
        res
    }
}

/* ---------- Jacobian Elliptic Curve Ops (y^2 = x^3 + b, a=0) ---------- */

#[derive(Clone, Copy)]
struct JacPt<const N: usize> {
    x: [u64; N],
    y: [u64; N],
    z: [u64; N],
}

#[inline(never)]
fn jac_dbl_mont<const N: usize, const N2: usize>(ctx: &MontCtx<N>, pt: &JacPt<N>) -> JacPt<N> {
    let p = &ctx.p;
    let a = ctx.sqr::<N2>(&pt.x);
    let b = ctx.sqr::<N2>(&pt.y);
    let c = ctx.sqr::<N2>(&b);
    let xb = add_mod(&pt.x, &b, p);
    let d1 = sub_mod(&sub_mod(&ctx.sqr::<N2>(&xb), &a, p), &c, p);
    let d = dbl_mod(&d1, p);
    let e = add_mod(&dbl_mod(&a, p), &a, p);
    let f = ctx.sqr::<N2>(&e);
    let x3 = sub_mod(&f, &dbl_mod(&d, p), p);
    let c8 = dbl_mod(&dbl_mod(&dbl_mod(&c, p), p), p);
    let y3 = sub_mod(&ctx.mul(&e, &sub_mod(&d, &x3, p)), &c8, p);
    let z3 = dbl_mod(&ctx.mul(&pt.y, &pt.z), p);
    JacPt { x: x3, y: y3, z: z3 }
}

#[inline(never)]
fn jac_madd_mont<const N: usize, const N2: usize>(
    ctx: &MontCtx<N>,
    pt: &JacPt<N>,
    x2: &[u64; N],
    y2: &[u64; N],
) -> JacPt<N> {
    let p = &ctx.p;
    let z1z1 = ctx.sqr::<N2>(&pt.z);
    let u2 = ctx.mul(x2, &z1z1);
    let s2 = ctx.mul(y2, &ctx.mul(&pt.z, &z1z1));
    let h = sub_mod(&u2, &pt.x, p);
    let hh = ctx.sqr::<N2>(&h);
    let i = dbl_mod(&dbl_mod(&hh, p), p);
    let j = ctx.mul(&h, &i);
    let r = dbl_mod(&sub_mod(&s2, &pt.y, p), p);
    let v = ctx.mul(&pt.x, &i);
    let x3 = sub_mod(&sub_mod(&ctx.sqr::<N2>(&r), &j, p), &dbl_mod(&v, p), p);
    let y3 = sub_mod(&ctx.mul(&r, &sub_mod(&v, &x3, p)), &dbl_mod(&ctx.mul(&pt.y, &j), p), p);
    let zh = add_mod(&pt.z, &h, p);
    let z3 = sub_mod(&sub_mod(&ctx.sqr::<N2>(&zh), &z1z1, p), &hh, p);
    JacPt { x: x3, y: y3, z: z3 }
}

#[inline(never)]
fn jac_dbl_pm<const N: usize, const N2: usize, const K: usize, const A: usize>(
    ctx: &PmCtx<N, N2, K, A>,
    pt: &JacPt<N>,
) -> JacPt<N> {
    let p = &ctx.p;
    let a = ctx.sqr(&pt.x);
    let b = ctx.sqr(&pt.y);
    let c = ctx.sqr(&b);
    let xb = add_mod(&pt.x, &b, p);
    let d1 = sub_mod(&sub_mod(&ctx.sqr(&xb), &a, p), &c, p);
    let d = dbl_mod(&d1, p);
    let e = add_mod(&dbl_mod(&a, p), &a, p);
    let f = ctx.sqr(&e);
    let x3 = sub_mod(&f, &dbl_mod(&d, p), p);
    let c8 = dbl_mod(&dbl_mod(&dbl_mod(&c, p), p), p);
    let y3 = sub_mod(&ctx.mul(&e, &sub_mod(&d, &x3, p)), &c8, p);
    let z3 = dbl_mod(&ctx.mul(&pt.y, &pt.z), p);
    JacPt { x: x3, y: y3, z: z3 }
}

#[inline(never)]
fn jac_madd_pm<const N: usize, const N2: usize, const K: usize, const A: usize>(
    ctx: &PmCtx<N, N2, K, A>,
    pt: &JacPt<N>,
    x2: &[u64; N],
    y2: &[u64; N],
) -> JacPt<N> {
    let p = &ctx.p;
    let z1z1 = ctx.sqr(&pt.z);
    let u2 = ctx.mul(x2, &z1z1);
    let s2 = ctx.mul(y2, &ctx.mul(&pt.z, &z1z1));
    let h = sub_mod(&u2, &pt.x, p);
    let hh = ctx.sqr(&h);
    let i = dbl_mod(&dbl_mod(&hh, p), p);
    let j = ctx.mul(&h, &i);
    let r = dbl_mod(&sub_mod(&s2, &pt.y, p), p);
    let v = ctx.mul(&pt.x, &i);
    let x3 = sub_mod(&sub_mod(&ctx.sqr(&r), &j, p), &dbl_mod(&v, p), p);
    let y3 = sub_mod(&ctx.mul(&r, &sub_mod(&v, &x3, p)), &dbl_mod(&ctx.mul(&pt.y, &j), p), p);
    let zh = add_mod(&pt.z, &h, p);
    let z3 = sub_mod(&sub_mod(&ctx.sqr(&zh), &z1z1, p), &hh, p);
    JacPt { x: x3, y: y3, z: z3 }
}

/* ---------- Independent Affine Curve Reference for jac_ok ---------- */

fn affine_dbl_ref<const N: usize>(x1: &[u64; N], y1: &[u64; N], p: &[u64; N], p_m2: &[u64; N]) -> ([u64; N], [u64; N]) {
    let x1sq = naive_mul_mod(x1, x1, p);
    let num = add_mod(&dbl_mod(&x1sq, p), &x1sq, p);
    let den = dbl_mod(y1, p);
    let inv_den = naive_pow_mod(&den, p_m2, p);
    let lam = naive_mul_mod(&num, &inv_den, p);
    let x3 = sub_mod(&naive_mul_mod(&lam, &lam, p), &dbl_mod(x1, p), p);
    let y3 = sub_mod(&naive_mul_mod(&lam, &sub_mod(x1, &x3, p), p), y1, p);
    (x3, y3)
}

fn affine_add_ref<const N: usize>(
    x1: &[u64; N], y1: &[u64; N],
    x2: &[u64; N], y2: &[u64; N],
    p: &[u64; N], p_m2: &[u64; N],
) -> ([u64; N], [u64; N]) {
    let num = sub_mod(y2, y1, p);
    let den = sub_mod(x2, x1, p);
    let inv_den = naive_pow_mod(&den, p_m2, p);
    let lam = naive_mul_mod(&num, &inv_den, p);
    let x3 = sub_mod(&sub_mod(&naive_mul_mod(&lam, &lam, p), x1, p), x2, p);
    let y3 = sub_mod(&naive_mul_mod(&lam, &sub_mod(x1, &x3, p), p), y1, p);
    (x3, y3)
}

fn rand_elem<const N: usize>(st: &mut u64, p: &[u64; N], k: usize) -> [u64; N] {
    let rem = k - 64 * (N - 1);
    let mask = if rem == 64 { u64::MAX } else { (1u64 << rem) - 1 };
    loop {
        let mut a = [0u64; N];
        for i in 0..N {
            a[i] = splitmix64(st);
        }
        a[N - 1] &= mask;
        if !cmp_ge(&a, p) && a.iter().any(|&x| x != 0) {
            return a;
        }
    }
}

/* ---------- Generic Specialized Cell Runner ---------- */

fn run_cell<const N: usize, const N2: usize, const K: usize, const A: usize>(
    cell_id: usize,
    p_pm: [u64; N],
    p_dense: [u64; N],
    repeats: usize,
) {
    let pm = PmCtx::<N, N2, K, A>::new(p_pm);
    let mt = MontCtx::<N>::new(p_dense);
    let mut st: u64 = 0x5432303332000001 ^ ((cell_id as u64) << 32) ^ (K as u64);

    let mut pm_st_ok = true;
    let mut mt_st_ok = true;
    let mut inv_ok = true;
    let mut jac_ok = true;

    let mut one = [0u64; N];
    one[0] = 1;
    let mut pm_m1 = p_pm;
    sub_assign(&mut pm_m1, &one);
    let mut dn_m1 = p_dense;
    sub_assign(&mut dn_m1, &one);

    for t in 0..26 {
        let (x, y) = if t == 0 {
            (pm_m1, pm_m1)
        } else if t == 1 {
            (one, pm_m1)
        } else {
            (rand_elem(&mut st, &p_pm, K), rand_elem(&mut st, &p_pm, K))
        };
        let ref_xy = naive_mul_mod(&x, &y, &p_pm);
        let ref_xx = naive_mul_mod(&x, &x, &p_pm);
        if pm.mul(&x, &y) != ref_xy || pm.sqr(&x) != ref_xx {
            pm_st_ok = false;
        }
        let (xd, yd) = if t == 0 {
            (dn_m1, dn_m1)
        } else if t == 1 {
            (one, dn_m1)
        } else {
            (rand_elem(&mut st, &p_dense, K), rand_elem(&mut st, &p_dense, K))
        };
        let ref_dxy = naive_mul_mod(&xd, &yd, &p_dense);
        let ref_dxx = naive_mul_mod(&xd, &xd, &p_dense);
        let xdm = mt.to_mont(&xd);
        let ydm = mt.to_mont(&yd);
        if mt.from_mont(&mt.mul(&xdm, &ydm)) != ref_dxy || mt.from_mont(&mt.sqr::<N2>(&xdm)) != ref_dxx {
            mt_st_ok = false;
        }
    }

    for _ in 0..8 {
        let x = rand_elem(&mut st, &p_pm, K);
        let ix = pm.inv(&x);
        if pm.mul(&x, &ix) != one {
            inv_ok = false;
        }
        let xd = rand_elem(&mut st, &p_dense, K);
        let xdm = mt.to_mont(&xd);
        let ixdm = mt.inv::<N2>(&xdm);
        if mt.from_mont(&mt.mul(&xdm, &ixdm)) != one {
            inv_ok = false;
        }
    }

    {
        let px = rand_elem(&mut st, &p_pm, K);
        let py = rand_elem(&mut st, &p_pm, K);
        let (rx2, ry2) = affine_dbl_ref(&px, &py, &p_pm, &pm.p_minus_2);
        let (rx3, ry3) = affine_add_ref(&rx2, &ry2, &px, &py, &p_pm, &pm.p_minus_2);
        let jp1 = JacPt { x: px, y: py, z: one };
        let jp2 = jac_dbl_pm(&pm, &jp1);
        let iz2 = pm.inv(&jp2.z);
        let iz2_2 = pm.sqr(&iz2);
        let iz2_3 = pm.mul(&iz2_2, &iz2);
        if pm.mul(&jp2.x, &iz2_2) != rx2 || pm.mul(&jp2.y, &iz2_3) != ry2 {
            jac_ok = false;
        }
        let jp3 = jac_madd_pm(&pm, &jp2, &px, &py);
        let iz3 = pm.inv(&jp3.z);
        let iz3_2 = pm.sqr(&iz3);
        let iz3_3 = pm.mul(&iz3_2, &iz3);
        if pm.mul(&jp3.x, &iz3_2) != rx3 || pm.mul(&jp3.y, &iz3_3) != ry3 {
            jac_ok = false;
        }

        let dx = rand_elem(&mut st, &p_dense, K);
        let dy = rand_elem(&mut st, &p_dense, K);
        let (dx2, dy2) = affine_dbl_ref(&dx, &dy, &p_dense, &mt.p_minus_2);
        let (dx3, dy3) = affine_add_ref(&dx2, &dy2, &dx, &dy, &p_dense, &mt.p_minus_2);
        let dxm = mt.to_mont(&dx);
        let dym = mt.to_mont(&dy);
        let dp1 = JacPt { x: dxm, y: dym, z: mt.r_mod };
        let dp2 = jac_dbl_mont::<N, N2>(&mt, &dp1);
        let diz2 = mt.inv::<N2>(&dp2.z);
        let diz2_2 = mt.sqr::<N2>(&diz2);
        let diz2_3 = mt.mul(&diz2_2, &diz2);
        if mt.from_mont(&mt.mul(&dp2.x, &diz2_2)) != dx2 || mt.from_mont(&mt.mul(&dp2.y, &diz2_3)) != dy2 {
            jac_ok = false;
        }
        let dp3 = jac_madd_mont::<N, N2>(&mt, &dp2, &dxm, &dym);
        let diz3 = mt.inv::<N2>(&dp3.z);
        let diz3_2 = mt.sqr::<N2>(&diz3);
        let diz3_3 = mt.mul(&diz3_2, &diz3);
        if mt.from_mont(&mt.mul(&dp3.x, &diz3_2)) != dx3 || mt.from_mont(&mt.mul(&dp3.y, &diz3_3)) != dy3 {
            jac_ok = false;
        }
    }

    assert!(pm_st_ok && mt_st_ok && inv_ok && jac_ok, "Self-test failed at cell {} (k={}, a={})", cell_id, K, A);

    let pm_a0 = rand_elem(&mut st, &p_pm, K);
    let pm_b0 = rand_elem(&mut st, &p_pm, K);
    let pm_px = rand_elem(&mut st, &p_pm, K);
    let pm_py = rand_elem(&mut st, &p_pm, K);
    let pm_jp0 = jac_dbl_pm(&pm, &JacPt { x: pm_px, y: pm_py, z: one });

    let mt_a0 = mt.to_mont(&rand_elem(&mut st, &p_dense, K));
    let mt_b0 = mt.to_mont(&rand_elem(&mut st, &p_dense, K));
    let mt_px = mt.to_mont(&rand_elem(&mut st, &p_dense, K));
    let mt_py = mt.to_mont(&rand_elem(&mut st, &p_dense, K));
    let mt_jp0 = jac_dbl_mont::<N, N2>(&mt, &JacPt { x: mt_px, y: mt_py, z: mt.r_mod });

    let time_pm = |seed_i: usize| -> (f64, f64, f64, f64, f64) {
        let mut x = pm_a0;
        x[0] ^= seed_i as u64;
        if cmp_ge(&x, &p_pm) { sub_assign(&mut x, &p_pm); }
        let b = black_box(pm_b0);
        let t0 = rdtsc_ordered();
        for _ in 0..MUL_ITERS {
            x = pm.mul(&x, &b);
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_mul = (t1 - t0) as f64 / MUL_ITERS as f64;

        let t0 = rdtsc_ordered();
        for _ in 0..SQR_ITERS {
            x = pm.sqr(&x);
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_sqr = (t1 - t0) as f64 / SQR_ITERS as f64;

        let t0 = rdtsc_ordered();
        for _ in 0..INV_ITERS {
            x = pm.inv(&x);
            x[0] ^= 1;
            if cmp_ge(&x, &p_pm) { sub_assign(&mut x, &p_pm); }
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_inv = (t1 - t0) as f64 / INV_ITERS as f64;

        let mut jp = black_box(pm_jp0);
        let ax = black_box(pm_px);
        let ay = black_box(pm_py);
        let t0 = rdtsc_ordered();
        for _ in 0..MADD_ITERS {
            jp = jac_madd_pm(&pm, &jp, &ax, &ay);
        }
        let t1 = rdtsc_ordered();
        black_box(jp);
        let c_madd = (t1 - t0) as f64 / MADD_ITERS as f64;

        let mut jp2 = black_box(pm_jp0);
        let t0 = rdtsc_ordered();
        for _ in 0..DBL_ITERS {
            jp2 = jac_dbl_pm(&pm, &jp2);
        }
        let t1 = rdtsc_ordered();
        black_box(jp2);
        let c_dbl = (t1 - t0) as f64 / DBL_ITERS as f64;

        (c_mul, c_sqr, c_inv, c_madd, c_dbl)
    };

    let time_mt = |seed_i: usize| -> (f64, f64, f64, f64, f64) {
        let mut x = mt_a0;
        x[0] ^= seed_i as u64;
        if cmp_ge(&x, &p_dense) { sub_assign(&mut x, &p_dense); }
        let b = black_box(mt_b0);
        let t0 = rdtsc_ordered();
        for _ in 0..MUL_ITERS {
            x = mt.mul(&x, &b);
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_mul = (t1 - t0) as f64 / MUL_ITERS as f64;

        let t0 = rdtsc_ordered();
        for _ in 0..SQR_ITERS {
            x = mt.sqr::<N2>(&x);
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_sqr = (t1 - t0) as f64 / SQR_ITERS as f64;

        let t0 = rdtsc_ordered();
        for _ in 0..INV_ITERS {
            x = mt.inv::<N2>(&x);
            x[0] ^= 1;
            if cmp_ge(&x, &p_dense) { sub_assign(&mut x, &p_dense); }
        }
        let t1 = rdtsc_ordered();
        black_box(x);
        let c_inv = (t1 - t0) as f64 / INV_ITERS as f64;

        let mut jp = black_box(mt_jp0);
        let ax = black_box(mt_px);
        let ay = black_box(mt_py);
        let t0 = rdtsc_ordered();
        for _ in 0..MADD_ITERS {
            jp = jac_madd_mont::<N, N2>(&mt, &jp, &ax, &ay);
        }
        let t1 = rdtsc_ordered();
        black_box(jp);
        let c_madd = (t1 - t0) as f64 / MADD_ITERS as f64;

        let mut jp2 = black_box(mt_jp0);
        let t0 = rdtsc_ordered();
        for _ in 0..DBL_ITERS {
            jp2 = jac_dbl_mont::<N, N2>(&mt, &jp2);
        }
        let t1 = rdtsc_ordered();
        black_box(jp2);
        let c_dbl = (t1 - t0) as f64 / DBL_ITERS as f64;

        (c_mul, c_sqr, c_inv, c_madd, c_dbl)
    };

    for w in 0..4 {
        black_box(time_pm(w));
        black_box(time_mt(w));
    }

    for rep in 0..repeats {
        let order = rep & 1;
        let (pm_res, mt_res) = if order == 0 {
            let a = time_pm(rep + 10);
            let b = time_mt(rep + 10);
            (a, b)
        } else {
            let b = time_mt(rep + 10);
            let a = time_pm(rep + 10);
            (a, b)
        };
        println!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{:.2}\t{:.2}\t{:.2}\t{:.2}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}\t{}",
            cell_id, K, N, A, rep, order,
            pm_res.0, mt_res.0,
            pm_res.1, mt_res.1,
            pm_res.2, mt_res.2,
            pm_res.3, mt_res.3,
            pm_res.4, mt_res.4,
            pm_st_ok as u8, mt_st_ok as u8, inv_ok as u8, jac_ok as u8
        );
    }
}

fn parse_limbs<const N: usize>(parts: &[&str]) -> [u64; N] {
    let mut out = [0u64; N];
    for i in 0..N {
        out[i] = u64::from_str_radix(parts[i], 16).expect("hex limb");
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: {} moduli.txt [repeats=61]", args[0]);
        std::process::exit(1);
    }
    let repeats: usize = if args.len() >= 3 { args[2].parse().unwrap() } else { 61 };
    let text = fs::read_to_string(&args[1]).expect("read moduli");

    println!("cell_id\tk\tn_limbs\ta_pm\trep\torder\tpm_mul\tmont_mul\tpm_sqr\tmont_sqr\tpm_inv\tmont_inv\tpm_madd\tmont_madd\tpm_dbl\tmont_dbl\tpm_ok\tmont_ok\tinv_ok\tjac_ok");

    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() { continue; }
        let halves: Vec<&str> = line.split('|').collect();
        let left: Vec<&str> = halves[0].split_whitespace().collect();
        let right: Vec<&str> = halves[1].split_whitespace().collect();
        let cell_id: usize = left[0].parse().unwrap();
        let k: usize = left[1].parse().unwrap();
        let _n_limbs: usize = left[2].parse().unwrap();
        let a_pm: usize = left[3].parse().unwrap();
        let pm_hex = &left[4..];
        let dn_hex = &right[..];
        match (k, a_pm) {
            (129, 81)  => run_cell::<3, 6, 129, 81>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (129, 115) => run_cell::<3, 6, 129, 115>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (129, 125) => run_cell::<3, 6, 129, 125>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (160, 31)  => run_cell::<3, 6, 160, 31>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (160, 76)  => run_cell::<3, 6, 160, 76>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (160, 86)  => run_cell::<3, 6, 160, 86>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (160, 91)  => run_cell::<3, 6, 160, 91>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 16)  => run_cell::<3, 6, 192, 16>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 33)  => run_cell::<3, 6, 192, 33>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 64)  => run_cell::<3, 6, 192, 64>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 105) => run_cell::<3, 6, 192, 105>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 127) => run_cell::<3, 6, 192, 127>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (192, 164) => run_cell::<3, 6, 192, 164>(cell_id, parse_limbs::<3>(pm_hex), parse_limbs::<3>(dn_hex), repeats),
            (224, 10)  => run_cell::<4, 8, 224, 10>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (224, 35)  => run_cell::<4, 8, 224, 35>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (224, 118) => run_cell::<4, 8, 224, 118>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (224, 130) => run_cell::<4, 8, 224, 130>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (224, 154) => run_cell::<4, 8, 224, 154>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (224, 197) => run_cell::<4, 8, 224, 197>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (256, 76)  => run_cell::<4, 8, 256, 76>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (256, 194) => run_cell::<4, 8, 256, 194>(cell_id, parse_limbs::<4>(pm_hex), parse_limbs::<4>(dn_hex), repeats),
            (257, 31)  => run_cell::<5, 10, 257, 31>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (257, 73)  => run_cell::<5, 10, 257, 73>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (257, 185) => run_cell::<5, 10, 257, 185>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (257, 207) => run_cell::<5, 10, 257, 207>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 105) => run_cell::<5, 10, 320, 105>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 129) => run_cell::<5, 10, 320, 129>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 169) => run_cell::<5, 10, 320, 169>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 212) => run_cell::<5, 10, 320, 212>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 274) => run_cell::<5, 10, 320, 274>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (320, 293) => run_cell::<5, 10, 320, 293>(cell_id, parse_limbs::<5>(pm_hex), parse_limbs::<5>(dn_hex), repeats),
            (384, 125) => run_cell::<6, 12, 384, 125>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            (384, 185) => run_cell::<6, 12, 384, 185>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            (384, 186) => run_cell::<6, 12, 384, 186>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            (384, 254) => run_cell::<6, 12, 384, 254>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            (384, 293) => run_cell::<6, 12, 384, 293>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            (384, 361) => run_cell::<6, 12, 384, 361>(cell_id, parse_limbs::<6>(pm_hex), parse_limbs::<6>(dn_hex), repeats),
            _ => panic!("Unsupported (k, a) = ({}, {})", k, a_pm),
        }
    }
}
