// Fresh T-1973 balanced sparse-secret MITM counter (our own Rust implementation).
// For each new job (b,w,curve,inst,n): build all splits ordered by descending prior
// C(floor(b/2),wl)*C(ceil(b/2),wh) with ties ascending wl; smaller side tabled,
// Gray-code order gen2; return measured early-exit m_adds, peak table entries,
// splits tried, recovered scalar and analytic full-split m_full.
use std::env;
use std::fs;
use std::io::{BufWriter, Write};

#[derive(Clone, Copy)]
struct Curve { b: u32, p: u64, bcoef: u64, r: u64, px: u64, py: u64, beta: u64, lam: u64 }

#[inline(always)]
fn mulmod(a: u64, b: u64, p: u64) -> u64 { ((a as u128 * b as u128) % p as u128) as u64 }
#[inline(always)]
fn inv_mod(a: u64, p: u64) -> u64 {
    let mut t: i128 = 0; let mut newt: i128 = 1; let mut r: i128 = p as i128; let mut newr: i128 = (a % p) as i128;
    while newr != 0 {
        let q = r / newr;
        let tt = t - q * newt; t = newt; newt = tt;
        let tr = r - q * newr; r = newr; newr = tr;
    }
    if t < 0 { t += p as i128; }
    t as u64
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Pt { x: u64, y: u64, inf: bool }
struct Ops { n: u64 }
impl Ops {
    #[inline(always)]
    fn add(&mut self, a: Pt, b: Pt, p: u64) -> Pt {
        self.n += 1; // every call counted, including additions with the identity
        if a.inf { return b; }
        if b.inf { return a; }
        let lam: u64;
        if a.x == b.x {
            if (a.y + b.y) % p == 0 { return Pt { x: 0, y: 0, inf: true }; }
            lam = mulmod(3 * mulmod(a.x, a.x, p) % p, inv_mod(2 * a.y % p, p), p);
        } else {
            lam = mulmod((b.y + p - a.y) % p, inv_mod((b.x + p - a.x) % p, p), p);
        }
        let x3 = (mulmod(lam, lam, p) + 2 * p - a.x - b.x) % p;
        let y3 = (mulmod(lam, (a.x + p - x3) % p, p) + p - a.y) % p;
        Pt { x: x3, y: y3, inf: false }
    }
    fn mul(&mut self, mut k: u64, p0: Pt, p: u64) -> Pt {
        let mut r = Pt { x: 0, y: 0, inf: true };
        let mut base = p0;
        while k > 0 {
            if k & 1 == 1 { r = self.add(r, base, p); }
            base = self.add(base, base, p);
            k >>= 1;
        }
        r
    }
}
fn neg(a: Pt, p: u64) -> Pt { if a.inf || a.y == 0 { a } else { Pt { x: a.x, y: p - a.y, inf: false } } }

fn comb(n: u32, k: u32) -> u64 {
    if k > n { return 0; }
    let k = k.min(n - k);
    let mut c: u64 = 1;
    for i in 1..=k { c = c * (n - k + i) as u64 / i as u64; }
    c
}

// Gray-code (revolving door) enumeration of all t-subsets of {0..n-1}; matches the
// recursive order described in the task lineage (gen2).
fn gen_masks(n: u32, t: u32) -> Vec<u64> {
    if t == 0 { return vec![0]; }
    if t == n { return vec![(1u64 << n) - 1]; }
    let a = gen_masks(n - 1, t);
    let b = gen_masks(n - 1, t - 1);
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(&a);
    for m in b.iter().rev() { out.push(m | (1u64 << (n - 1))); }
    out
}

struct Split { wl: u32, cl: u64, ch: u64, prior: u64 }
fn splits(b: u32, w: u32) -> Vec<Split> {
    let h_l = b / 2; let h_h = b - h_l;
    let mut v = Vec::new();
    for wl in 0..=w {
        if wl > h_l || w - wl > h_h { continue; }
        let cl = comb(h_l, wl); let ch = comb(h_h, w - wl);
        v.push(Split { wl, cl, ch, prior: cl * ch });
    }
    v.sort_by(|x, y| y.prior.cmp(&x.prior).then(x.wl.cmp(&y.wl)));
    v
}
fn full_cost(b: u32, w: u32) -> u64 {
    let h_l = b / 2; let h_h = b - h_l;
    let mut tot = (b - 1) as u64;
    for wl in 0..=w {
        if wl > h_l || w - wl > h_h { continue; }
        let cl = comb(h_l, wl); let ch = comb(h_h, w - wl);
        let (ct, wt, ce, we) = if cl <= ch { (cl, wl, ch, w - wl) } else { (ch, w - wl, cl, wl) };
        let f1 = (wt as u64) + 2 * (ct - 1) + (we as u64);
        let f2 = f1 + 2 * (ce - 1);
        tot += f2;
    }
    tot
}

struct MitmOut { adds: u64, peak: u64, tried: u32, full: u64, found: u64, pre: u64, exact: u32, ok: u32 }

fn run_mitm(c: &Curve, n: u64, w: u32) -> MitmOut {
    let p = c.p; let r = c.r;
    let b = 64 - r.leading_zeros();
    let h_l = b / 2; let h_h = b - h_l;
    let pre: u64 = (b - 1) as u64;
    // powers of two multiples of P (B-1 doublings), counted as pre-additions in the linear ledger
    let mut pw = vec![Pt { x: c.px, y: c.py, inf: false }; b as usize];
    for j in 1..b as usize { pw[j] = Pt { x: mulmod((1u128.checked_shl(j as u32).unwrap_or(0) as u128 % r as u128) as u64, 0, 1), y: 0, inf: true }; }
    // Recompute 2^j P with the same Ops object; initial ops=0, then reset baseline after pre.
    let mut ops = Ops { n: 0 };
    pw[0] = Pt { x: c.px, y: c.py, inf: false };
    for j in 1..b as usize { pw[j] = ops.add(pw[j - 1], pw[j - 1], p); }
    let _ = pre;
    let pre_ops = ops.n; // should equal b-1
    let npw: Vec<Pt> = pw.iter().map(|&a| neg(a, p)).collect();
    // Q = n P (instance generation not counted)
    let save_ops = ops.n;
    let q = ops.mul(n, Pt { x: c.px, y: c.py, inf: false }, p);
    ops.n = save_ops;
    let _ = q;
    // Keep Ops synchronized with actual operations; every split table/enumeration uses ops.add.
    let _ = pre_ops;
    // We re-run with a clean ops counter from zero, adding pre_ops explicitly only for reported adds.
    let mut qpt = Pt { x: 0, y: 0, inf: true };
    { let mut tmp = Ops { n: 0 }; qpt = tmp.mul(n, Pt { x: c.px, y: c.py, inf: false }, p); }
    let sp = splits(b as u32, w);
    // Rebuild ops counting carefully: define table addition count via actual ops increments.
    let mut total_pre = (b - 1) as u64; // equals ops.n after precompute; pw built above
    let mut accumulated: u64 = total_pre;
    let mut peak: u64 = 0; let mut tried: u32 = 0; let mut found_mask: Option<(u64,u64)> = None; let mut found_n: u64 = 0;
    let mut adds_result: u64 = 0;
    for s in &sp {
        let wl = s.wl; let wh = w - wl; let cl = s.cl; let ch = s.ch;
        let (bt, mt, wt, be, me, we) = if cl <= ch { (0u32, h_l, wl, h_l, h_h, wh) } else { (h_l, h_h, wh, 0u32, h_l, wl) };
        let ct = comb(mt, wt); let ce = comb(me, we);
        if ct > peak { peak = ct; }
        tried += 1;
        let masks_t = gen_masks(mt, wt);
        let mut table: std::collections::HashMap<Pt, u64> = std::collections::HashMap::with_capacity((ct as usize) * 2 + 1);
        let mut ops_t = Ops { n: 0 };
        let mut s_pt = Pt { x: 0, y: 0, inf: true };
        let mut prev: u64 = 0;
        for (idx, &mask) in masks_t.iter().enumerate() {
            if idx == 0 {
                s_pt = Pt { x: 0, y: 0, inf: true };
                for j in 0..mt { if (mask >> j) & 1 == 1 { s_pt = ops_t.add(s_pt, pw[(bt + j) as usize], p); } }
            } else {
                let d = mask ^ prev; let rem = d & prev; let add = d & mask;
                s_pt = ops_t.add(s_pt, npw[(bt + rem.trailing_zeros()) as usize], p);
                s_pt = ops_t.add(s_pt, pw[(bt + add.trailing_zeros()) as usize], p);
            }
            prev = mask;
            table.insert(s_pt, mask);
        }
        // enumeration
        let masks_e = gen_masks(me, we);
        let mut ops_e = Ops { n: 0 };
        let mut rp = qpt; let mut prev_e: u64 = 0; let mut hit: Option<u64> = None; let mut hit_e: u64 = 0;
        for (idx, &mask) in masks_e.iter().enumerate() {
            if idx == 0 {
                rp = qpt;
                for j in 0..me { if (mask >> j) & 1 == 1 { rp = ops_e.add(rp, npw[(be + j) as usize], p); } }
            } else {
                let d = mask ^ prev_e; let rem = d & prev_e; let add = d & mask;
                rp = ops_e.add(rp, pw[(be + rem.trailing_zeros()) as usize], p);
                rp = ops_e.add(rp, npw[(be + add.trailing_zeros()) as usize], p);
            }
            prev_e = mask;
            if let Some(&mt_mask) = table.get(&rp) {
                hit = Some(mt_mask); hit_e = mask; break;
            }
        }
        adds_result = accumulated + ops_t.n + ops_e.n;
        if let Some(tmask) = hit {
            let mut n_t: u64 = 0; let mut n_e: u64 = 0;
            for j in 0..mt { if (tmask >> j) & 1 == 1 { n_t |= 1u64 << (bt + j); } }
            for j in 0..me { if (hit_e >> j) & 1 == 1 { n_e |= 1u64 << (be + j); } }
            found_mask = Some((n_t, n_e)); found_n = n_t + n_e;
            // continue to full accumulation for analytic check only? break now
            break;
        }
        accumulated += ops_t.n + ops_e.n;
    }
    let full = full_cost(b as u32, w);
    let mut check = Ops { n: 0 };
    let chk = check.mul(found_n % r, Pt { x: c.px, y: c.py, inf: false }, p);
    let ok = if found_mask.is_some() && !chk.inf && chk.x == qpt.x && chk.y == qpt.y { 1 } else { 0 };
    let exact = if found_mask.is_some() && found_n == n { 1 } else { 0 };
    MitmOut { adds: adds_result, peak, tried, full, found: found_n, pre: total_pre, exact, ok }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves_t1973.txt".into());
    let jobs_path = args.get(2).cloned().unwrap_or_else(|| "jobs_new_t1973.tsv".into());
    let out_path = args.get(3).cloned().unwrap_or_else(|| "mitm_new_t1973.tsv".into());
    let txt = fs::read_to_string(&curves_path).unwrap();
    let mut curves: Vec<Curve> = Vec::new();
    for line in txt.lines() {
        let line = line.trim(); if line.is_empty() || line.starts_with('#') { continue; }
        let v: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        curves.push(Curve { b: v[0] as u32, p: v[1], bcoef: v[2], r: v[3], px: v[4], py: v[5], beta: v[6], lam: v[7] });
    }
    let jt = fs::read_to_string(&jobs_path).unwrap();
    let f = fs::File::create(&out_path).unwrap();
    let mut bw = BufWriter::new(f);
    writeln!(bw, "b\tw\tci\tinst\tn\tm_adds\tm_peak\tm_tried\tm_full\tm_true\tm_pre\tm_exact\tm_ok\tm_nfound").unwrap();
    for line in jt.lines() {
        let line = line.trim(); if line.is_empty() { continue; }
        let v: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (b, w, ci, inst, n) = (v[0], v[1] as u32, v[2], v[3], v[4]);
        let idx = if b == 40 { ci as usize } else { 8 + ci as usize };
        let c = curves[idx];
        let o = run_mitm(&c, n, w);
        writeln!(bw, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", b, w, ci, inst, n, o.adds, o.peak, o.tried, o.full, o.found, o.pre, o.exact, o.ok, o.found).unwrap();
        println!("MITM b={} w={} ci={} inst={} m_adds={} m_full={} m_peak={} tried={} ok={} exact={}", b, w, ci, inst, o.adds, o.full, o.peak, o.tried, o.ok, o.exact);
    }
}
