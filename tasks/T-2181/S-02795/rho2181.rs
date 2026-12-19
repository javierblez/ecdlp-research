// rho2181.rs - fresh A=2 negation-map parallel rho for T-2181.
// Written from scratch for this task; no prior or peer engine source was reused or executed.
// Usage: rho2181 <curves.txt> <curve_idx> <J> <m> <arm: rand|det> <sessions> <seedbase>
// Outputs one JSON line per session with solve_since (detecting walker's own additions
// since its previous distinguished point) and diagnostics.

use std::env;
use std::fs;
use std::io::{self, Write};
use std::time::Instant;

const W: usize = 64;
const DB: u64 = 10;
const MAXM: usize = 16;

#[inline(always)]
fn rotl(x: u64, k: u32) -> u64 { (x << k) | (x >> (64 - k)) }

struct Rng { s: [u64; 4] }

impl Rng {
    fn from_key(mut key: u64) -> Rng {
        let mut s = [0u64; 4];
        for i in 0..4 {
            key = key.wrapping_add(0x9E3779B97F4A7C15);
            let mut z = key;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
            s[i] = z ^ (z >> 31);
        }
        Rng { s }
    }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let result = rotl(self.s[1].wrapping_mul(5), 7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = rotl(self.s[3], 45);
        result
    }
    fn below(&mut self, n: u64) -> u64 {
        // n > 0; rejection-free fixed-width multiply-shift for the small ranges used here
        ((self.next() as u128 * n as u128) >> 64) as u64
    }
}

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
struct Fp {
    p: u64,
    pinv: u64, // -p^{-1} mod 2^64
    r1: u64,   // 2^64 mod p
    r2: u64,   // 2^128 mod p
}

impl Fp {
    fn new(p: u64) -> Fp {
        // Newton iteration for p^{-1} mod 2^64
        let mut inv: u64 = 1;
        for _ in 0..6 { inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv))); }
        let pinv = inv.wrapping_neg();
        let r1 = ((1u128 << 64) % p as u128) as u64;
        let r2 = ((r1 as u128 * r1 as u128) % p as u128) as u64;
        Fp { p, pinv, r1, r2 }
    }
    #[inline(always)]
    fn redc(&self, t: u128) -> u64 {
        let m = (t as u64).wrapping_mul(self.pinv);
        let u = ((t + (m as u128) * (self.p as u128)) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
    #[inline(always)]
    fn to_mont(&self, a: u64) -> u64 { self.redc((a as u128) * (self.r2 as u128)) }
    #[inline(always)]
    fn from_mont(&self, a: u64) -> u64 { self.redc(a as u128) }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 { self.redc((a as u128) * (b as u128)) }
    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 { let s = a + b; if s >= self.p { s - self.p } else { s } }
    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 { if a >= b { a - b } else { a + self.p - b } }
    #[inline(always)]
    fn neg(&self, a: u64) -> u64 { if a == 0 { 0 } else { self.p - a } }
    fn pow(&self, a: u64, mut e: u64) -> u64 {
        let mut r = self.r1;
        let mut x = a;
        while e > 0 {
            if e & 1 == 1 { r = self.mul(r, x); }
            x = self.mul(x, x);
            e >>= 1;
        }
        r
    }
    #[inline(always)]
    fn inv(&self, a: u64) -> u64 { self.pow(a, self.p - 2) }
}

#[derive(Clone, Copy)]
struct Jac { x: u64, y: u64, z: u64 } // all Montgomery; z==0 means infinity

impl Fp {
    #[inline(always)]
    fn jdouble(&self, q: Jac) -> Jac {
        if q.z == 0 || q.y == 0 { return Jac { x: 0, y: 0, z: 0 }; }
        let yy = self.mul(q.y, q.y);
        let xyy = self.mul(q.x, yy);
        let s = self.mul(xyy, self.to_mont(4));
        let xx = self.mul(q.x, q.x);
        let m = self.mul(xx, self.to_mont(3)); // a = 0
        let mm = self.mul(m, m);
        let two_s = self.add(s, s);
        let x3 = self.sub(mm, two_s);
        let yyyy = self.mul(yy, yy);
        let eight_yyyy = self.mul(yyyy, self.to_mont(8));
        let y3 = self.sub(self.mul(m, self.sub(s, x3)), eight_yyyy);
        let z3 = self.mul(self.add(q.y, q.y), q.z);
        Jac { x: x3, y: y3, z: z3 }
    }
    #[inline(always)]
    fn jadd_mixed(&self, q: Jac, ax: u64, ay: u64) -> Jac {
        if q.z == 0 { return Jac { x: ax, y: ay, z: self.r1 }; }
        let zz = self.mul(q.z, q.z);
        let u2 = self.mul(ax, zz);
        let zzz = self.mul(zz, q.z);
        let s2 = self.mul(ay, zzz);
        let h = self.sub(u2, q.x);
        let r = self.sub(s2, q.y);
        if h == 0 {
            if r == 0 { return self.jdouble(q); }
            return Jac { x: 0, y: 0, z: 0 };
        }
        let hh = self.mul(h, h);
        let hhh = self.mul(h, hh);
        let v = self.mul(q.x, hh);
        let x3 = self.sub(self.sub(self.mul(r, r), hhh), self.add(v, v));
        let y3 = self.sub(self.mul(r, self.sub(v, x3)), self.mul(q.y, hhh));
        let z3 = self.mul(q.z, h);
        Jac { x: x3, y: y3, z: z3 }
    }
    fn scalar_mul(&self, k: u64, px: u64, py: u64) -> (u64, u64) {
        // px,py affine Montgomery; returns affine Montgomery
        let mut r = Jac { x: 0, y: 0, z: 0 };
        let mut started = false;
        for bit in (0..64).rev() {
            if started { r = self.jdouble(r); }
            if (k >> bit) & 1 == 1 {
                if !started { r = Jac { x: px, y: py, z: self.r1 }; started = true; }
                else { r = self.jadd_mixed(r, px, py); }
            }
        }
        if r.z == 0 { return (0, 0); }
        let zi = self.inv(r.z);
        let zi2 = self.mul(zi, zi);
        let x = self.mul(r.x, zi2);
        let y = self.mul(r.y, self.mul(zi2, zi));
        (x, y)
    }
    #[inline(always)]
    fn jac_to_affine(&self, q: Jac) -> (u64, u64) {
        if q.z == 0 { return (0, 0); }
        let zi = self.inv(q.z);
        let zi2 = self.mul(zi, zi);
        (self.mul(q.x, zi2), self.mul(q.y, self.mul(zi2, zi)))
    }
}

struct Uf {
    parent: Vec<usize>,
    sign: Vec<i8>,
    off: Vec<u64>,
    known: Vec<bool>,
    val: Vec<u64>,
    r: u64,
    inv2: u64,
}

impl Uf {
    fn new(n: usize, r: u64) -> Uf {
        Uf {
            parent: (0..n).collect(),
            sign: vec![1; n],
            off: vec![0; n],
            known: vec![false; n],
            val: vec![0; n],
            r,
            inv2: (r + 1) / 2,
        }
    }
    fn reset(&mut self, m: usize) {
        let n = m + 1;
        for i in 0..n {
            self.parent[i] = i;
            self.sign[i] = 1;
            self.off[i] = 0;
            self.known[i] = false;
            self.val[i] = 0;
        }
        self.known[m] = true;
        self.val[m] = 0;
    }
    #[inline(always)]
    fn sgn(&self, s: i8, x: u64) -> u64 {
        if s > 0 { x % self.r } else if x == 0 { 0 } else { self.r - (x % self.r) }
    }
    fn find(&mut self, v: usize) -> (usize, i8, u64) {
        if self.parent[v] == v { return (v, 1, 0); }
        let p = self.parent[v];
        let (root, sp, dp) = self.find(p);
        let sv = self.sign[v];
        let ns = sv * sp;
        let nd = (self.sgn(sv, dp) + self.off[v]) % self.r;
        self.parent[v] = root;
        self.sign[v] = ns;
        self.off[v] = nd;
        (root, ns, nd)
    }
    // Add relation n_u = eps*n_v + d (mod r). Returns false on inconsistency.
    fn relate(&mut self, u: usize, v: usize, eps: i8, d: u64) -> bool {
        let (ru, su, du) = self.find(u);
        let (rv, sv, dv) = self.find(v);
        let r = self.r;
        // rhs = eps*dv + d - du
        let rhs = (self.sgn(eps, dv) + d % r + r - du) % r;
        if ru == rv {
            if su == eps * sv {
                return rhs == 0;
            }
            // 2*su*n_root = rhs => n_root = su*rhs/2
            let n = self.sgn(su, ((rhs as u128 * self.inv2 as u128) % r as u128) as u64);
            if self.known[ru] {
                return self.val[ru] == n;
            }
            self.known[ru] = true;
            self.val[ru] = n;
            return true;
        }
        // n_ru = S*n_rv + D
        let s = su * eps * sv;
        let dd = self.sgn(su, rhs);
        if self.known[ru] && self.known[rv] {
            let chk = (self.sgn(s, self.val[rv]) + dd) % r;
            if self.val[ru] != chk { return false; }
        } else if self.known[ru] && !self.known[rv] {
            // n_rv = S*(n_ru - D)
            let diff = (self.val[ru] + r - dd) % r;
            self.known[rv] = true;
            self.val[rv] = self.sgn(s, diff);
        }
        self.parent[ru] = rv;
        self.sign[ru] = s;
        self.off[ru] = dd;
        true
    }
    fn all_known(&mut self, m: usize) -> bool {
        for q in 0..m {
            let (rt, _, _) = self.find(q);
            if !self.known[rt] { return false; }
        }
        true
    }
    fn recover(&mut self, q: usize) -> u64 {
        let (rt, s, d) = self.find(q);
        (self.sgn(s, self.val[rt]) + d) % self.r
    }
}

#[derive(Clone, Copy)]
struct Walker {
    x: u64, // Montgomery
    y: u64, // Montgomery, canonical sign
    c: u64, // coefficient mod r
    id: usize, // 0..m-1 wild target, m tame
    e: i8,
    steps: u64, // additions since previous DP
    cap_reseeds: u64,
    ring: [u64; 4],
    hp: usize,
    esc: bool,
}

#[derive(Clone, Copy)]
struct Entry {
    x: u64,
    y: u64,
    c: u64,
    e: i8,
    id: u8, // 0..15 target, 16 tame
    used: bool,
}

#[inline(always)]
fn canonicalize(fp: &Fp, w: &mut Walker, r: u64) {
    let yn = fp.from_mont(w.y);
    if fp.p - yn < yn {
        w.y = fp.p - w.y;
        w.c = if w.c == 0 { 0 } else { r - w.c };
        if w.id != 16 { // wild walker has target component
            // tame id == m (<=16), but wild ids are 0..m-1 and tame is m; sign e matters only for wild
        }
    }
}

// Canonicalize with explicit tame flag (tame id is m, so we pass is_tame).
#[inline(always)]
fn canon_walker(fp: &Fp, w: &mut Walker, r: u64, is_tame: bool) {
    let yn = fp.from_mont(w.y);
    if fp.p - yn < yn {
        w.y = fp.p - w.y;
        w.c = if w.c == 0 { 0 } else { r - w.c };
        if !is_tame { w.e = -w.e; }
    }
}

struct Params {
    jmax: usize,
    m: usize,
    arm_det: bool,
    seedbase: u64,
    ci: usize,
    sessions: u64,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 8 {
        eprintln!("usage: rho2181 <curves.txt> <curve_idx> <J> <m> <rand|det> <sessions> <seedbase>");
        std::process::exit(2);
    }
    let curves_path = &args[1];
    let ci: usize = args[2].parse().unwrap();
    let nj: usize = args[3].parse().unwrap();
    let m: usize = args[4].parse().unwrap();
    let arm = args[5].as_str();
    let arm_det = match arm { "det" => true, "rand" => false, _ => { eprintln!("bad arm"); std::process::exit(2); } };
    let sessions: u64 = args[6].parse().unwrap();
    let seedbase: u64 = args[7].parse().unwrap();
    let text = fs::read_to_string(curves_path).expect("curves file");
    let mut fields: Option<Vec<u64>> = None;
    for line in text.lines() {
        let t: Vec<u64> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
        if t.len() >= 7 && t[0] as usize == ci { fields = Some(t); break; }
    }
    let cv = fields.expect("curve not found");
    let p = cv[2];
    let r = cv[3];
    let px = cv[4];
    let py = cv[5];
    let bnorm = cv[6];
    let fp = Fp::new(p);
    let pxm = fp.to_mont(px);
    let pym = fp.to_mont(py);
    let _bm = fp.to_mont(bnorm);
    let inv2 = (r + 1) / 2;
    let _ = inv2;

    let params = Params { jmax: nj, m, arm_det, seedbase, ci, sessions };

    // Shared per-session storage across sessions.
    let mut table: Vec<Entry> = vec![Entry { x: 0, y: 0, c: 0, e: 1, id: 0, used: false }; 1 << 16];
    let tmask = table.len() - 1;
    let mut n_j: Vec<u64> = vec![0; MAXM];
    let mut qx: Vec<u64> = vec![0; MAXM];
    let mut qy: Vec<u64> = vec![0; MAXM];
    let mut sx: Vec<u64> = vec![0; nj];
    let mut sy: Vec<u64> = vec![0; nj];
    let mut sa: Vec<u64> = vec![0; nj];
    let mut ws: Vec<Walker> = vec![Walker { x: 0, y: 0, c: 0, id: 0, e: 1, steps: 0, cap_reseeds: 0, ring: [0; 4], hp: 0, esc: false }; W];
    let mut uf = Uf::new(m + 1, r);

    let mut den = [0u64; W];
    let mut pre = [0u64; W + 1];
    let mut invden = [0u64; W];
    let mut jsel = [0usize; W];
    let mut jx = [0u64; W];
    let mut jy = [0u64; W];
    let mut special = [false; W];

    let nt = ((W as f64) / (1.0 + (m as f64).sqrt()) + 0.5).floor() as usize;
    let nt = nt.max(1).min(W - 1);
    let cap: u64 = 20u64 << DB;
    let dp_mask: u64 = (1u64 << DB) - 1;
    let sess_cap: u64 = ((80.0 * (r as f64).sqrt() * (m as f64).sqrt()) as u64) + 1000;
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let t_start = Instant::now();

    for sess in 0..sessions {
        let key = mix64(seedbase ^ (ci as u64).wrapping_mul(0x9E3779B97F4A7C15)
            ^ (nj as u64).wrapping_mul(0xD1B54A32D192ED03)
            ^ sess.wrapping_mul(0x94D049BB133111EB)
            ^ 0x21812026A5A5A5A5);
        // Target logs and jump scalars, independent of m and arm.
        let mut rng_t = Rng::from_key(key ^ 0x1111222233334444);
        for j in 0..MAXM {
            n_j[j] = 1 + rng_t.below(r - 1);
        }
        // Jump scalars
        let mut rng_j = Rng::from_key(key ^ 0x5555666677778888);
        for j in 0..nj {
            sa[j] = 1 + rng_j.below(r - 1);
        }
        // Walker start coefficients
        let mut rng_w = Rng::from_key(key ^ 0x9999AAAABBBBCCCC);
        let mut start_a = [0u64; W];
        for i in 0..W {
            start_a[i] = 1 + rng_w.below(r - 1);
        }
        // Escape RNG stream, arm-specific.
        let arm_salt = if arm_det { 0xDEADBEEF12345678u64 } else { 0xCAFEBABE87654321u64 };
        let mut rng_e = Rng::from_key(key ^ arm_salt);

        // Jump points S_j and targets Q_j
        for j in 0..MAXM {
            let (qxv, qyv) = fp.scalar_mul(n_j[j], pxm, pym);
            qx[j] = qxv; qy[j] = qyv;
        }
        for j in 0..nj {
            let (x, y) = fp.scalar_mul(sa[j], pxm, pym);
            sx[j] = x; sy[j] = y;
        }
        // Fresh DP table and union-find for this session.
        for e in table.iter_mut() { e.used = false; }
        uf.reset(m);

        // Initialise walkers.
        for i in 0..W {
            let is_tame = i < nt;
            let id = if is_tame { m } else { (i - nt) % m };
            let (mut x, mut y) = fp.scalar_mul(start_a[i], pxm, pym);
            // Add target Q_id for wild walkers.
            if !is_tame {
                // affine add generic to handle rare coincidence with mixed add
                let (ax, ay) = fp.jac_to_affine(Jac { x: qx[id], y: qy[id], z: fp.r1 });
                let (rx, ry) = fp_affine_add(&fp, x, y, ax, ay);
                x = rx; y = ry;
            }
            // If point at infinity (0,0) rare, perturb scalar deterministically.
            let mut tries = 0u64;
            while x == 0 && y == 0 {
                tries += 1;
                let a = 1 + mix64(key ^ 0xABCD0000 ^ i as u64 ^ tries) % (r - 1);
                let (xx, yy) = fp.scalar_mul(a, pxm, pym);
                if is_tame { x = xx; y = yy; }
                else {
                    let (ax, ay) = fp.jac_to_affine(Jac { x: qx[id], y: qy[id], z: fp.r1 });
                    let (rx, ry) = fp_affine_add(&fp, xx, yy, ax, ay);
                    x = rx; y = ry;
                }
            }
            let mut w = Walker { x, y, c: start_a[i], id, e: 1, steps: 0, cap_reseeds: 0, ring: [0; 4], hp: 0, esc: false };
            canon_walker(&fp, &mut w, r, is_tame);
            for t in 0..4 { w.ring[t] = u64::MAX; }
            w.ring[0] = w.x;
            w.hp = 0;
            ws[i] = w;
        }

        let mut adds: u64 = 0;
        let mut dps: u64 = 0;
        let mut nesc: u64 = 0;
        let mut caps: u64 = 0;
        let mut cens: u64 = 0;
        let mut solved: u64 = 0;
        let mut ok: u64 = 1;
        let mut badrel: u64 = 0;
        let mut solve_since: u64 = 0;

        'session: loop {
            // Phase 1: choose jump indices and build batch inversion denominators.
            for i in 0..W {
                let w = &mut ws[i];
                let xn = fp.from_mont(w.x);
                let mut j = (mix64(xn ^ 0x6A09E667F3BCC909) % (nj as u64)) as usize;
                if w.esc {
                    if arm_det {
                        j = (j + 1) % nj;
                    } else {
                        let off = 1 + (rng_e.below((nj - 1) as u64) as usize);
                        j = (j + off) % nj;
                    }
                    w.esc = false;
                }
                jsel[i] = j;
                let xj = sx[j]; let yj = sy[j];
                jx[i] = xj; jy[i] = yj;
                let d = fp.sub(w.x, xj);
                if d == 0 {
                    special[i] = true;
                    den[i] = fp.r1; // placeholder 1
                } else {
                    special[i] = false;
                    den[i] = d;
                }
            }
            // Batch inversion in Montgomery domain.
            pre[0] = fp.r1;
            for i in 0..W { pre[i + 1] = fp.mul(pre[i], den[i]); }
            let mut acc = fp.inv(pre[W]);
            for i in (0..W).rev() {
                invden[i] = fp.mul(acc, pre[i]);
                acc = fp.mul(acc, den[i]);
            }

            // Phase 2: execute one lockstep round in walker order.
            for i in 0..W {
                adds += 1;
                if adds > sess_cap { cens = 1; break 'session; }
                let is_tame = i < nt;
                let j = jsel[i];
                let xj = jx[i]; let yj = jy[i];
                let w = &mut ws[i];
                if special[i] {
                    // Same x: use generic affine add/double.
                    let (rx, ry) = fp_affine_add(&fp, w.x, w.y, xj, yj);
                    if rx == 0 && ry == 0 {
                        // Point at infinity: reseed walker (rare).
                        reseed_walker(&fp, w, &mut Rng::from_key(mix64(key ^ adds ^ (i as u64) ^ 0x7777)), is_tame, j, r, pxm, pym, &qx, &qy, &sx, &sy, &sa);
                        continue;
                    }
                    w.x = rx; w.y = ry;
                } else {
                    let num = fp.sub(w.y, yj);
                    let lam = fp.mul(num, invden[i]);
                    let lam2 = fp.mul(lam, lam);
                    let x3 = fp.sub(fp.sub(lam2, w.x), xj);
                    let y3 = fp.sub(fp.mul(lam, fp.sub(w.x, x3)), w.y);
                    w.x = x3; w.y = y3;
                }
                w.c = (w.c + sa[j]) % r;
                w.steps += 1;
                canon_walker(&fp, w, r, is_tame);

                // Cycle window lags 2..4.
                let mut hit = false;
                for g in 2..=4usize {
                    let idx = (w.hp + 4 - (g - 1)) & 3;
                    if w.ring[idx] == w.x { hit = true; break; }
                }
                if hit { nesc += 1; w.esc = true; }
                w.hp = (w.hp + 1) & 3;
                w.ring[w.hp] = w.x;

                let xn = fp.from_mont(w.x);
                if (xn & dp_mask) == 0 {
                    dps += 1;
                    let since = w.steps;
                    // Insert / collide in DP table.
                    let h = (mix64(w.x ^ w.y.rotate_left(17)) as usize) & tmask;
                    let mut t = h;
                    loop {
                        if !table[t].used {
                            table[t] = Entry { x: w.x, y: w.y, c: w.c, e: w.e, id: w.id as u8, used: true };
                            break;
                        }
                        if table[t].x == w.x && table[t].y == w.y {
                            // collision: relation between stored entry u and current v
                            let e1 = table[t];
                            let u = e1.id as usize;
                            let v = w.id;
                            if !(u == m && v == m) {
                                let e1s = if u == m { 1i8 } else { e1.e };
                                let e2s = if v == m { 1i8 } else { w.e };
                                let dd = sgn_r(e1s, (w.c + r - e1.c) % r, r);
                                let eps = e1s * e2s;
                                if !uf.relate(u, v, eps, dd) { badrel += 1; }
                                if uf.all_known(m) {
                                    solved = 1;
                                    solve_since = since;
                                    // Recover all target logs and check against planted n_j.
                                    let mut allok = true;
                                    for q in 0..m {
                                        let rec = uf.recover(q);
                                        if rec != n_j[q] { allok = false; break; }
                                    }
                                    ok = if allok && badrel == 0 { 1 } else { 0 };
                                    break 'session;
                                }
                            }
                            break;
                        }
                        t = (t + 1) & tmask;
                    }
                    w.steps = 0;
                } else if w.steps > cap {
                    // trail cap since previous DP exceeded: reseed walker
                    caps += 1;
                    w.cap_reseeds += 1;
                    let mut rr = Rng::from_key(mix64(key ^ (adds.wrapping_mul(0x9E3779B97F4A7C15)) ^ (i as u64) ^ 0x5555 ^ w.cap_reseeds));
                    reseed_walker(&fp, w, &mut rr, is_tame, if is_tame { 0 } else { w.id }, r, pxm, pym, &qx, &qy, &sx, &sy, &sa);
                }
            }
        }

        // Note: if censored without solve, ok is not meaningful; report solved=0/ok=0.
        if cens == 1 || solved == 0 { ok = 0; }
        writeln!(out, "{{\"curve\":{},\"curve_id\":{},\"J\":{},\"m\":{},\"arm\":\"{}\",\"session\":{},\"solve_since\":{},\"adds\":{},\"dps\":{},\"escapes\":{},\"cap_reseeds\":{},\"cens\":{},\"solved\":{},\"ok\":{},\"badrel\":{}}}",
            ci, cv[0], nj, m, arm, sess, solve_since, adds, dps, nesc, caps, cens, solved, ok, badrel).unwrap();
        out.flush().unwrap();
        if sess % 5 == 4 {
            eprintln!("curve {} J {} m {} arm {} sess {}/{} elapsed {:.1}s", ci, nj, m, arm, sess + 1, sessions, t_start.elapsed().as_secs_f64());
        }
    }
    let _ = params;
}

#[inline(always)]
fn sgn_r(s: i8, x: u64, r: u64) -> u64 {
    let x = x % r;
    if s > 0 { x } else if x == 0 { 0 } else { r - x }
}

fn fp_affine_add(fp: &Fp, x1: u64, y1: u64, x2: u64, y2: u64) -> (u64, u64) {
    // All Montgomery; returns (0,0) for infinity.
    if x1 == 0 && y1 == 0 { return (x2, y2); }
    if x2 == 0 && y2 == 0 { return (x1, y1); }
    if x1 == x2 {
        if y1 == y2 {
            if y1 == 0 { return (0, 0); }
            // double: slope = 3x^2/(2y)
            let num = fp.mul(fp.mul(x1, x1), fp.to_mont(3));
            let den = fp.add(y1, y1);
            let lam = fp.mul(num, fp.inv(den));
            let x3 = fp.sub(fp.mul(lam, lam), fp.add(x1, x1));
            let y3 = fp.sub(fp.mul(lam, fp.sub(x1, x3)), y1);
            return (x3, y3);
        } else if fp.add(y1, y2) == 0 {
            return (0, 0);
        } else {
            // impossible on non-singular curve for equal x unless y2=-y1 handled above
            return (0, 0);
        }
    }
    let num = fp.sub(y2, y1);
    let den = fp.sub(x2, x1);
    let lam = fp.mul(num, fp.inv(den));
    let x3 = fp.sub(fp.sub(fp.mul(lam, lam), x1), x2);
    let y3 = fp.sub(fp.mul(lam, fp.sub(x1, x3)), y1);
    (x3, y3)
}

#[allow(clippy::too_many_arguments)]
fn reseed_walker(fp: &Fp, w: &mut Walker, rng: &mut Rng, is_tame: bool, id: usize, r: u64, pxm: u64, pym: u64,
                 qx: &[u64], qy: &[u64], sx: &[u64], sy: &[u64], sa: &[u64]) {
    let _ = (sx, sy, sa);
    loop {
        let a = 1 + rng.below(r - 1);
        let (mut x, mut y) = fp.scalar_mul(a, pxm, pym);
        if !is_tame {
            let (ax, ay) = fp.jac_to_affine(Jac { x: qx[id], y: qy[id], z: fp.r1 });
            let (rx, ry) = fp_affine_add(fp, x, y, ax, ay);
            x = rx; y = ry;
        }
        if !(x == 0 && y == 0) {
            w.x = x; w.y = y; w.c = a; w.e = 1; w.steps = 0; w.esc = false;
            for t in 0..4 { w.ring[t] = u64::MAX; }
            w.ring[0] = w.x; w.hp = 0;
            canon_walker(fp, w, r, is_tame);
            break;
        }
    }
}
