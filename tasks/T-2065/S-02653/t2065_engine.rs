// T-1978 fresh shared-table multi-target rho engine (Rust, no crates, no peer code).
// Negation-map (A=2) DP-continuing walk over 10 certified 36-bit curves, W=128 lockstep
// walkers with Montgomery batch inversion, shared full-point DP table, J=256 shared jumps,
// two escape rules (0 = index+1 class-functional, 1 = random-different), trail cap fixed at
// 8*ceil(sqrt(r)) non-DP steps independent of m, signed union-find over m targets + tame node.
// Writes packed 40-byte rows in order (curve, session, m_idx, escape).
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const NCURVES: usize = 10;
const NSESS: usize = 15;
const MS: [usize; 7] = [1, 2, 4, 8, 16, 32, 64];
const NESC: usize = 2;
const MAXW: usize = 256;
const MAXJ: usize = 1024;
const ARMS: [(usize, usize); 3] = [(256, 128), (1024, 128), (256, 256)];
const DB: u32 = 10;
const SEEDBASE: u64 = 19782026;
const CAPMULT: u64 = 8;
const MAXSLOTS: usize = 1 << 19;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
#[inline(always)]
fn rotl(x: u64, k: u32) -> u64 { (x << k) | (x >> (64 - k)) }

struct Rng { s: [u64; 4] }
impl Rng {
    fn new(seed: u64) -> Rng {
        let mut s = [0u64; 4];
        let mut x = seed;
        for i in 0..4 {
            x = x.wrapping_add(0x9e3779b97f4a7c15);
            s[i] = mix64(x);
        }
        Rng { s }
    }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let r = rotl(self.s[1].wrapping_mul(5), 7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = rotl(self.s[3], 45);
        r
    }
    #[inline(always)]
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

// ---- 64-bit Montgomery field for p < 2^62 ----
#[derive(Clone, Copy)]
struct Fp { p: u64, pinv: u64, r2: u64, one: u64, two_m: u64, three_m: u64 }
impl Fp {
    fn new(p: u64) -> Fp {
        let mut inv = 1u64;
        for _ in 0..6 { inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv))); }
        let pinv = inv.wrapping_neg();
        let r1 = ((1u128 << 64) % (p as u128)) as u64;
        let r2 = ((r1 as u128 * r1 as u128) % (p as u128)) as u64;
        let mut f = Fp { p, pinv, r2, one: r1, two_m: 0, three_m: 0 };
        f.two_m = f.add_m(r1, r1);
        f.three_m = f.add_m(f.two_m, r1);
        f
    }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        let t = (a as u128) * (b as u128);
        let m = (t as u64).wrapping_mul(self.pinv);
        let u = ((t + (m as u128) * (self.p as u128)) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
    #[inline(always)]
    fn add_m(&self, a: u64, b: u64) -> u64 { let s = a + b; if s >= self.p { s - self.p } else { s } }
    #[inline(always)]
    fn sub_m(&self, a: u64, b: u64) -> u64 { if a >= b { a - b } else { a + self.p - b } }
    #[inline(always)]
    fn neg_m(&self, a: u64) -> u64 { if a == 0 { 0 } else { self.p - a } }
    #[inline(always)]
    fn dbl_m(&self, a: u64) -> u64 { self.add_m(a, a) }
    #[inline(always)]
    fn to_m(&self, a: u64) -> u64 { self.mul(a % self.p, self.r2) }
    #[inline(always)]
    fn from_m(&self, a: u64) -> u64 { self.mul(a, 1) }
    fn inv_m(&self, a: u64) -> u64 {
        let mut e = self.p - 2;
        let mut base = a;
        let mut res = self.one;
        while e > 0 {
            if e & 1 == 1 { res = self.mul(res, base); }
            base = self.mul(base, base);
            e >>= 1;
        }
        res
    }
}

#[inline(always)]
fn add_r(a: u64, b: u64, r: u64) -> u64 { let s = a + b; if s >= r { s - r } else { s } }
#[inline(always)]
fn sub_r(a: u64, b: u64, r: u64) -> u64 { if a >= b { a - b } else { a + r - b } }
#[inline(always)]
fn neg_r(a: u64, r: u64) -> u64 { if a == 0 { 0 } else { r - a } }
#[inline(always)]
fn sgn_r(s: i32, a: u64, r: u64) -> u64 { if s > 0 { a } else { neg_r(a, r) } }
#[inline(always)]
fn mul_r(a: u64, b: u64, r: u64) -> u64 { (((a as u128) * (b as u128)) % (r as u128)) as u64 }

#[derive(Clone, Copy)]
struct Jac { x: u64, y: u64, z: u64, inf: bool }

fn jac_double(fp: &Fp, p: &Jac) -> Jac {
    if p.inf || p.y == 0 { return Jac { x: 0, y: 0, z: 0, inf: true }; }
    let a = fp.mul(p.x, p.x);
    let b = fp.mul(p.y, p.y);
    let c = fp.mul(b, b);
    let t1 = fp.add_m(p.x, b);
    let t2 = fp.mul(t1, t1);
    let t3 = fp.sub_m(fp.sub_m(t2, a), c);
    let d = fp.dbl_m(t3);
    let e = fp.mul(fp.three_m, a);
    let f = fp.mul(e, e);
    let x3 = fp.sub_m(f, fp.dbl_m(d));
    let c2 = fp.dbl_m(c);
    let c4 = fp.dbl_m(c2);
    let c8 = fp.dbl_m(c4);
    let y3 = fp.sub_m(fp.mul(e, fp.sub_m(d, x3)), c8);
    let z3 = fp.mul(fp.dbl_m(p.y), p.z);
    Jac { x: x3, y: y3, z: z3, inf: false }
}

fn jac_add(fp: &Fp, p: &Jac, q: &Jac) -> Jac {
    if p.inf { return *q; }
    if q.inf { return *p; }
    let z1z1 = fp.mul(p.z, p.z);
    let z2z2 = fp.mul(q.z, q.z);
    let u1 = fp.mul(p.x, z2z2);
    let u2 = fp.mul(q.x, z1z1);
    let s1 = fp.mul(p.y, fp.mul(q.z, z2z2));
    let s2 = fp.mul(q.y, fp.mul(p.z, z1z1));
    let h = fp.sub_m(u2, u1);
    let r = fp.sub_m(s2, s1);
    if h == 0 {
        if r == 0 { return jac_double(fp, p); }
        return Jac { x: 0, y: 0, z: 0, inf: true };
    }
    let hh = fp.mul(h, h);
    let hhh = fp.mul(h, hh);
    let v = fp.mul(u1, hh);
    let x3 = fp.sub_m(fp.sub_m(fp.mul(r, r), hhh), fp.dbl_m(v));
    let y3 = fp.sub_m(fp.mul(r, fp.sub_m(v, x3)), fp.mul(s1, hhh));
    let z3 = fp.mul(fp.mul(p.z, q.z), h);
    Jac { x: x3, y: y3, z: z3, inf: false }
}

fn jac_add_affine(fp: &Fp, p: &Jac, qx: u64, qy: u64) -> Jac {
    if p.inf { return Jac { x: qx, y: qy, z: fp.one, inf: false }; }
    let z1z1 = fp.mul(p.z, p.z);
    let u2 = fp.mul(qx, z1z1);
    let s2 = fp.mul(qy, fp.mul(p.z, z1z1));
    let h = fp.sub_m(u2, p.x);
    let rr = fp.sub_m(s2, p.y);
    if h == 0 {
        if rr == 0 { return jac_double(fp, p); }
        return Jac { x: 0, y: 0, z: 0, inf: true };
    }
    let hh = fp.mul(h, h);
    let hhh = fp.mul(h, hh);
    let v = fp.mul(p.x, hh);
    let x3 = fp.sub_m(fp.sub_m(fp.mul(rr, rr), hhh), fp.dbl_m(v));
    let y3 = fp.sub_m(fp.mul(rr, fp.sub_m(v, x3)), fp.mul(p.y, hhh));
    let z3 = fp.mul(p.z, h);
    Jac { x: x3, y: y3, z: z3, inf: false }
}

fn jac_to_affine(fp: &Fp, p: &Jac) -> Option<(u64, u64)> {
    if p.inf || p.z == 0 { return None; }
    let zi = fp.inv_m(p.z);
    let zi2 = fp.mul(zi, zi);
    let x = fp.mul(p.x, zi2);
    let y = fp.mul(p.y, fp.mul(zi2, zi));
    Some((x, y))
}

fn scalar_mul_affine(fp: &Fp, k: u64, px: u64, py: u64) -> Option<(u64, u64)> {
    let mut acc = Jac { x: 0, y: 0, z: 0, inf: true };
    let mut base = Jac { x: px, y: py, z: fp.one, inf: false };
    let mut e = k;
    while e > 0 {
        if e & 1 == 1 { acc = jac_add(fp, &acc, &base); }
        base = jac_double(fp, &base);
        e >>= 1;
    }
    jac_to_affine(fp, &acc)
}

#[derive(Clone)]
struct Curve { id: usize, p: u64, r: u64, px: u64, py: u64, targets: [u64; 64] }

struct Ctx {
    fp: Fp,
    r: u64,
    px_m: u64, py_m: u64,
    q_m: Vec<(u64, u64)>,
    sa: [u64; MAXJ],
    jx: [u64; MAXJ],
    jy: [u64; MAXJ],
}

fn build_ctx(cur: &Curve, s: usize, jdim: usize) -> Ctx {
    let fp = Fp::new(cur.p);
    let px_m = fp.to_m(cur.px);
    let py_m = fp.to_m(cur.py);
    let mut q_m = Vec::with_capacity(64);
    for i in 0..64 {
        let (x, y) = scalar_mul_affine(&fp, cur.targets[i], px_m, py_m).expect("Q nonzero");
        q_m.push((x, y));
    }
    let mut rng = Rng::new(SEEDBASE.wrapping_mul(1000003).wrapping_add((cur.id as u64) * 7919).wrapping_add((s as u64) * 104729).wrapping_add(1));
    let mut sa = [0u64; MAXJ];
    for j in 0..jdim { sa[j] = 1 + rng.below(cur.r - 1); }
    let mut jx = [0u64; MAXJ]; let mut jy = [0u64; MAXJ];
    for j in 0..jdim {
        let (x, y) = scalar_mul_affine(&fp, sa[j], px_m, py_m).expect("S_j");
        jx[j] = x; jy[j] = y;
    }
    Ctx { fp, r: cur.r, px_m, py_m, q_m, sa, jx, jy }
}

#[derive(Clone, Copy)]
struct Slot { x: u64, y: u64, c: u64, id: i16, e: i8, pad: u8 }
const EMPTY: Slot = Slot { x: 0, y: 0, c: 0, id: -2, e: 0, pad: 0 };

#[derive(Clone)]
struct Walker {
    x: u64, y: u64, // Mont coords (canonical y)
    c: u64,
    e: i32,          // 0 tame, +1/-1 wild
    tid: i32,        // -1 tame else target
    esc: bool,
    since: u32,
    hist: [u64; 8],
    hp: usize,
}

struct Uf {
    par: [usize; 65], sg: [i32; 65], pot: [u64; 65], known: [bool; 65], val: [u64; 65],
    bad: u64,
}
impl Uf {
    fn new(m: usize) -> Uf {
        let mut u = Uf { par: [0; 65], sg: [1; 65], pot: [0; 65], known: [false; 65], val: [0; 65], bad: 0 };
        for i in 0..=m { u.par[i] = i; }
        u.known[m] = true; u.val[m] = 0;
        u
    }
    fn find(&mut self, v: usize, r: u64) -> (usize, i32, u64) {
        let mut path = [0usize; 65];
        let mut n = 0usize;
        let mut u = v;
        while self.par[u] != u { path[n] = u; n += 1; u = self.par[u]; }
        let root = u;
        let mut cs: i32 = 1; let mut cp: u64 = 0;
        for i in (0..n).rev() {
            let w = path[i];
            let sw = self.sg[w]; let pw = self.pot[w];
            let ns = sw * cs;
            let np = add_r(sgn_r(sw, cp, r), pw, r);
            self.sg[w] = ns; self.pot[w] = np; self.par[w] = root;
            cs = ns; cp = np;
        }
        (root, cs, cp)
    }
    fn relate(&mut self, u: usize, v: usize, eps: i32, d: u64, r: u64) -> i32 {
        let (ru, su, pu) = self.find(u, r);
        let (rv, sv, pv) = self.find(v, r);
        if ru != rv {
            let t1 = add_r(sgn_r(eps, pv, r), d, r);
            let t2 = sub_r(t1, pu, r);
            let t = sgn_r(su, t2, r);
            let ns = su * eps * sv;
            self.par[ru] = rv; self.sg[ru] = ns; self.pot[ru] = t;
            if self.known[ru] {
                let x0 = sub_r(self.val[ru], t, r);
                let x = sgn_r(ns, x0, r);
                if self.known[rv] {
                    if self.val[rv] != x { self.bad += 1; }
                } else {
                    self.known[rv] = true; self.val[rv] = x;
                }
            }
            1
        } else {
            let rhs = add_r(sgn_r(eps, pv, r), d, r);
            if su == eps * sv {
                let l = sub_r(pu, rhs, r);
                if l != 0 { self.bad += 1; }
                0
            } else {
                let num = sub_r(rhs, pu, r);
                let inv2 = (r + 1) / 2;
                let t = sgn_r(su, mul_r(num, inv2, r), r);
                if self.known[ru] {
                    if self.val[ru] != t { self.bad += 1; }
                    0
                } else {
                    self.known[ru] = true; self.val[ru] = t;
                    1
                }
            }
        }
    }
}

fn target_known(uf: &mut Uf, m: usize, r: u64) -> bool {
    for q in 0..m {
        let (rt, _, _) = uf.find(q, r);
        if !uf.known[rt] { return false; }
    }
    true
}

struct Row {
    m_idx: u8, esc: u8, solved: u8, flags: u8,
    adds: u32, dps: u32, entries: u32, nesc: u32, hit_all: u32, hit_inf: u32, hit_use: u32, rec_chk: u32,
    capr: u16, degen: u16,
}

fn row_bytes(row: &Row) -> [u8; 40] {
    let mut b = [0u8; 40];
    b[0] = row.m_idx; b[1] = row.esc; b[2] = row.solved; b[3] = row.flags;
    b[4..8].copy_from_slice(&row.adds.to_le_bytes());
    b[8..12].copy_from_slice(&row.dps.to_le_bytes());
    b[12..16].copy_from_slice(&row.entries.to_le_bytes());
    b[16..20].copy_from_slice(&row.nesc.to_le_bytes());
    b[20..24].copy_from_slice(&row.hit_all.to_le_bytes());
    b[24..28].copy_from_slice(&row.hit_inf.to_le_bytes());
    b[28..32].copy_from_slice(&row.hit_use.to_le_bytes());
    b[32..36].copy_from_slice(&row.rec_chk.to_le_bytes());
    b[36..38].copy_from_slice(&row.capr.to_le_bytes());
    b[38..40].copy_from_slice(&row.degen.to_le_bytes());
    b
}

fn rec_checksum(rec: &[u64]) -> u32 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &v in rec { h = (h ^ v).wrapping_mul(0x100000001b3); }
    ((h ^ (h >> 32)) & 0xffffffff) as u32
}

fn init_walker(fp: &Fp, cur: &Curve, ctx: &Ctx, tame: bool, tid: i32, rng: &mut Rng) -> Walker {
    loop {
        let a = rng.below(cur.r);
        let mut jp = Jac { x: 0, y: 0, z: 0, inf: true };
        if a != 0 {
            let (ax, ay) = scalar_mul_affine(fp, a, ctx.px_m, ctx.py_m).expect("aP");
            jp = Jac { x: ax, y: ay, z: fp.one, inf: false };
        }
        let mut e: i32; let mut c: u64;
        if tame {
            e = 0; c = a;
        } else {
            let (qx, qy) = ctx.q_m[tid as usize];
            jp = jac_add_affine(fp, &jp, qx, qy);
            e = 1; c = a;
        }
        if jp.inf || jp.z == 0 { continue; }
        let aff = jac_to_affine(fp, &jp);
        if aff.is_none() { continue; }
        let (x, mut y) = aff.unwrap();
        let yt = fp.from_m(y);
        let nyt = cur.p - yt;
        if nyt < yt {
            y = fp.to_m(nyt);
            c = neg_r(c, cur.r);
            if e != 0 { e = -e; }
        }
        let xt = fp.from_m(x);
        let mut hist = [u64::MAX; 8];
        hist[0] = xt;
        return Walker { x, y, c, e, tid: if tame { -1 } else { tid }, esc: false, since: 0, hist, hp: 0 };
    }
}

fn run_session(cur: &Curve, ctx: &Ctx, jdim: usize, wdim: usize, m: usize, mi: usize, esc_mode: usize, s: usize) -> Row {
    let fp = &ctx.fp;
    let r = ctx.r;
    let mask: u64 = (1u64 << DB) - 1;
    let wseed = SEEDBASE.wrapping_mul(1000003)
        .wrapping_add((cur.id as u64) * 7919)
        .wrapping_add((s as u64) * 104729)
        .wrapping_add((mi as u64) * 15485863)
        .wrapping_add((esc_mode as u64) * 32452843)
        .wrapping_add(0x5151);
    let mut rng = Rng::new(wseed);
    let nt = ((wdim as f64) / (1.0 + (m as f64).sqrt()) + 0.5).floor() as usize;
    let nt = if nt < 1 { 1 } else if nt > wdim - 1 { wdim - 1 } else { nt };
    let mut ws: Vec<Walker> = Vec::with_capacity(wdim);
    for i in 0..wdim {
        if i < nt { ws.push(init_walker(fp, cur, ctx, true, -1, &mut rng)); }
        else { let tid = ((i - nt) % m) as i32; ws.push(init_walker(fp, cur, ctx, false, tid, &mut rng)); }
    }
    let mut erng = Rng::new(mix64(wseed ^ 0x1234567aabbccdd));
    let cap: u64 = CAPMULT * ((r as f64).sqrt().ceil() as u64);
    let budget: u64 = ((80.0 * ((r as f64) * (m as f64)).sqrt()).ceil() as u64) + 1000;
    let m_idx = mi as u8;
    let slots: usize = match m { 1 => 1 << 14, 2 | 4 => 1 << 15, 8 => 1 << 16, 16 => 1 << 17, 32 => 1 << 18, _ => 1 << 19 };
    let tmask: usize = slots - 1;
    let mut table: Vec<Slot> = vec![EMPTY; slots];
    let mut uf = Uf::new(m);
    let mut adds: u64 = 0; let mut dps: u64 = 0; let mut entries: u64 = 0; let mut nesc: u64 = 0;
    let mut hit_all: u64 = 0; let mut hit_inf: u64 = 0; let mut hit_use: u64 = 0;
    let mut capr: u64 = 0; let mut degen: u64 = 0;
    let mut solved = false; let mut censored = false;
    let mut den = [0u64; MAXW]; let mut pre = [0u64; MAXW]; let mut iv = [0u64; MAXW];
    let mut jj = [0usize; MAXW]; let mut spec = [false; MAXW];
    while !solved && !censored {
        for i in 0..wdim {
            let w = &ws[i];
            let xt = fp.from_m(w.x);
            let j0 = (((((xt.wrapping_mul(0x9e3779b97f4a7c15)) >> 32) as u128 * (jdim as u128)) >> 32) as usize) % jdim;
            jj[i] = if w.esc {
                if esc_mode == 0 { (j0 + 1) % jdim } else { (j0 + 1 + (erng.below((jdim - 1) as u64) as usize)) % jdim }
            } else { j0 };
        }
        for i in 0..wdim {
            ws[i].esc = false;
            let dx = fp.sub_m(ctx.jx[jj[i]], ws[i].x);
            if dx == 0 { spec[i] = true; den[i] = fp.one; } else { spec[i] = false; den[i] = dx; }
        }
        let mut acc = fp.one;
        for i in 0..wdim { pre[i] = acc; acc = fp.mul(acc, den[i]); }
        let mut ia = fp.inv_m(acc);
        for ii in (0..wdim).rev() { iv[ii] = fp.mul(ia, pre[ii]); ia = fp.mul(ia, den[ii]); }
        for i in 0..wdim {
            if solved || censored { break; }
            adds += 1;
            if adds > budget { censored = true; break; }
            let j = jj[i];
            let sjx = ctx.jx[j]; let sjy = ctx.jy[j];
            let w_x = ws[i].x; let w_y = ws[i].y;
            let (nx, ny);
            if spec[i] {
                if w_y == sjy {
                    // doubling R + R
                    let two_y = fp.dbl_m(w_y);
                    if two_y == 0 { degen += 1; let tame = ws[i].e == 0; let tid = ws[i].tid; ws[i] = init_walker(fp, cur, ctx, tame, if tame { -1 } else { tid }, &mut rng); continue; }
                    let x2 = fp.mul(w_x, w_x);
                    let num = fp.mul(fp.three_m, x2);
                    let lam = fp.mul(num, fp.inv_m(two_y));
                    let x3 = fp.sub_m(fp.sub_m(fp.mul(lam, lam), w_x), sjx);
                    let y3 = fp.sub_m(fp.mul(lam, fp.sub_m(w_x, x3)), w_y);
                    nx = x3; ny = y3;
                } else {
                    // R + S = infinity (S == -R)
                    degen += 1;
                    let tame = ws[i].e == 0; let tid = ws[i].tid;
                    ws[i] = init_walker(fp, cur, ctx, tame, if tame { -1 } else { tid }, &mut rng);
                    continue;
                }
            } else {
                let lam = fp.mul(fp.sub_m(sjy, w_y), iv[i]);
                let x3 = fp.sub_m(fp.sub_m(fp.mul(lam, lam), w_x), sjx);
                let y3 = fp.sub_m(fp.mul(lam, fp.sub_m(w_x, x3)), w_y);
                nx = x3; ny = y3;
            }
            if nx == 0 && ny == 0 {
                degen += 1;
                let tame = ws[i].e == 0; let tid = ws[i].tid;
                ws[i] = init_walker(fp, cur, ctx, tame, if tame { -1 } else { tid }, &mut rng);
                continue;
            }
            let mut ny = ny;
            // coefficient of R + S_j first, then canonical sign flip applies to the sum
            ws[i].c = add_r(ws[i].c, ctx.sa[j], r);
            let ny_t = fp.from_m(ny);
            if cur.p - ny_t < ny_t {
                ny = fp.neg_m(ny);
                ws[i].c = neg_r(ws[i].c, r);
                ws[i].e = -ws[i].e;
            }
            ws[i].since += 1;
            ws[i].x = nx; ws[i].y = ny;
            let xt = fp.from_m(nx);
            {
                let hp = ws[i].hp;
                let mut hit = 0usize;
                for g in 2..=4usize {
                    let idx = (hp + 8 - (g - 1)) & 7;
                    if ws[i].hist[idx] == xt { hit = g; break; }
                }
                if hit != 0 { nesc += 1; ws[i].esc = true; }
                let nhp = (hp + 1) & 7;
                ws[i].hp = nhp;
                ws[i].hist[nhp] = xt;
            }
            if (xt & mask) == 0 {
                dps += 1;
                ws[i].since = 0;
                let yt = fp.from_m(ny);
                let h = mix64(nx ^ rotl(yt, 23) ^ 0x9e3779b97f4a7c15);
                let mut t = (h as usize) & tmask;
                loop {
                    if table[t].id == -2 {
                        table[t] = Slot { x: nx, y: yt, c: ws[i].c, id: ws[i].tid as i16, e: ws[i].e as i8, pad: 0 };
                        entries += 1;
                        break;
                    }
                    if table[t].x == nx && table[t].y == yt {
                        hit_all += 1;
                        let e1 = table[t].id;
                        let u: usize = if e1 < 0 { m } else { e1 as usize };
                        let v: usize = if ws[i].tid < 0 { m } else { ws[i].tid as usize };
                        if !(u == m && v == m) {
                            let e1s: i32 = if u == m { 1 } else { table[t].e as i32 };
                            let e2s: i32 = if v == m { 1 } else { ws[i].e as i32 };
                            if !(u == v && e1s == e2s) {
                                hit_inf += 1;
                                let d0 = sub_r(ws[i].c, table[t].c, r);
                                let dd = sgn_r(e1s, d0, r);
                                let eps = e1s * e2s;
                                hit_use += uf.relate(u, v, eps, dd, r) as u64;
                                if target_known(&mut uf, m, r) { solved = true; break; }
                            }
                        }
                        break;
                    }
                    t = (t + 1) & tmask;
                }
                if solved { break; }
            } else if ws[i].since as u64 > cap {
                capr += 1;
                let tame = ws[i].e == 0; let tid = ws[i].tid;
                ws[i] = init_walker(fp, cur, ctx, tame, if tame { -1 } else { tid }, &mut rng);
                continue;
            }
        }
    }
    let mut flags: u8 = 0; let mut rec_chk: u32 = 0; let mut solved_flag = 0u8;
    if solved && !censored {
        let mut rec = [0u64; 64];
        let mut all_ok = true;
        for q in 0..m {
            let (rt, sq, pq) = uf.find(q, r);
            let nq = add_r(sgn_r(sq, uf.val[rt], r), pq, r);
            rec[q] = nq;
            if !uf.known[rt] || nq != cur.targets[q] { all_ok = false; }
        }
        if uf.bad != 0 { all_ok = false; }
        for q in 0..m {
            let kp = scalar_mul_affine(fp, rec[q], ctx.px_m, ctx.py_m);
            match kp {
                Some((x, y)) => if x != ctx.q_m[q].0 || y != ctx.q_m[q].1 { all_ok = false; }
                None => all_ok = false,
            }
        }
        rec_chk = rec_checksum(&rec[..m]);
        if all_ok { flags |= 1; solved_flag = 1; } else { flags |= 2; solved_flag = 0; }
    }
    Row { m_idx, esc: esc_mode as u8, solved: solved_flag, flags,
        adds: adds as u32, dps: dps as u32, entries: entries as u32, nesc: nesc as u32,
        hit_all: hit_all as u32, hit_inf: hit_inf as u32, hit_use: hit_use as u32,
        rec_chk, capr: capr as u16, degen: degen as u16 }
}


fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves.tsv".to_string());
    let out_path = args.get(2).cloned().unwrap_or_else(|| "rows.bin".to_string());
    let nthreads: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(10);
    let limit: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(usize::MAX);
    let f = File::open(&curves_path).expect("open curves");
    let mut curves: Vec<Curve> = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let t = line.trim();
        if t.is_empty() { continue; }
        let v: Vec<u64> = t.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let mut targets = [0u64; 64];
        for i in 0..64 { targets[i] = v[5 + i]; }
        curves.push(Curve { id: v[0] as usize, p: v[1], r: v[2], px: v[3], py: v[4], targets });
    }
    assert_eq!(curves.len(), NCURVES);
    let mut tasks: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for arm in 0..ARMS.len() { for ci in 0..NCURVES { for s in 0..NSESS { for mi in 0..MS.len() { for e in 0..NESC { tasks.push((arm, ci, s, mi, e)); } } } } }
    if limit < tasks.len() { tasks.truncate(limit); }
    let ntasks = tasks.len();
    let tasks = Arc::new(tasks);
    let curves = Arc::new(curves);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, Row)>();
    let mut handles = Vec::new();
    for _ in 0..nthreads {
        let curves = Arc::clone(&curves);
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || {
            let mut cached_key: Option<(usize, usize, usize)> = None;
            let mut ctx: Option<Ctx> = None;
            loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= ntasks { break; }
                let (arm, ci, s, mi, e) = tasks[idx];
                let (jdim, wdim) = ARMS[arm];
                if cached_key != Some((ci, s, jdim)) {
                    ctx = Some(build_ctx(&curves[ci], s, jdim));
                    cached_key = Some((ci, s, jdim));
                }
                let row = run_session(&curves[ci], ctx.as_ref().unwrap(), jdim, wdim, MS[mi], mi, e, s);
                tx.send((idx, row)).unwrap();
            }
        }));
    }
    drop(tx);
    let mut out: Vec<Option<Row>> = (0..ntasks).map(|_| None).collect();
    let mut done = 0usize;
    for (idx, row) in rx {
        out[idx] = Some(row);
        done += 1;
        if done % 600 == 0 { eprintln!("progress {}/{}", done, ntasks); }
    }
    for h in handles { h.join().unwrap(); }
    let mut w = std::io::BufWriter::new(File::create(&out_path).expect("create out"));
    for i in 0..ntasks { w.write_all(&row_bytes(out[i].as_ref().unwrap())).unwrap(); }
    w.flush().unwrap();
    eprintln!("done rows={}", ntasks);
}
