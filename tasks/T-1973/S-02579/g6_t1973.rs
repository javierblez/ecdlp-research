// Fresh T-1973 G6 class-walk DP-rho engine (our own Rust implementation).
// Semantics follow the described S-02508 lineage: canonical G6 representative (smallest plain x in
// {x,beta x,beta^2 x}, lower y sign), 16 walkers, J=256 jump points each a random linear combo
// a_j*P+b_j*Q, jump index from plain canonical x via hash, deterministic index+1 escape on cycle
// lags 2..12, DP on low DB bits of canonical plain x, trail cap 40*2^DB steps since last DP/reset,
// global cap 30*sqrt(r) on adds+11*restarts, and cost = walk additions + all setup/restart additions
// (jump table, walker starts, restarts) counted as in the lineage.
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

const MASK: u64 = u64::MAX;
const GOLD: u64 = 0x9E3779B97F4A7C15;
const HD: usize = 12;
const W: usize = 16;
const NJ: usize = 256;

#[inline(always)]
fn splitmix_next(st: &mut u64) -> u64 {
    *st = st.wrapping_add(GOLD);
    let mut z = *st;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}
#[derive(Clone, Copy)]
struct Curve { b: u32, p: u64, bcoef: u64, r: u64, px: u64, py: u64, beta: u64, lam: u64 }
#[derive(Clone, Copy)]
struct Job { b: u32, w: u32, ci: u32, inst: u32, n: u64, db: u32 }

#[inline(always)]
fn mulp(a: u64, b: u64, p: u64) -> u64 { ((a as u128 * b as u128) % p as u128) as u64 }
#[inline(always)]
fn mulr(a: u64, b: u64, r: u64) -> u64 { ((a as u128 * b as u128) % r as u128) as u64 }
#[inline(always)]
fn addp(a: u64, b: u64, p: u64) -> u64 { let s = a + b; if s >= p { s - p } else { s } }
#[inline(always)]
fn subp(a: u64, b: u64, p: u64) -> u64 { if a >= b { a - b } else { a + p - b } }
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
#[derive(Clone, Copy)]
struct G6Ops { n: u64 }
impl G6Ops {
    #[inline(always)]
    fn add(&mut self, a: Pt, b: Pt, p: u64) -> Pt {
        if a.inf { return b; }
        if b.inf { return a; }
        self.n += 1;
        let lam: u64;
        if a.x == b.x {
            if addp(a.y, b.y, p) == 0 { return Pt { x: 0, y: 0, inf: true }; }
            let x2 = mulp(a.x, a.x, p);
            let num = addp(addp(addp(x2, x2, p), x2, p), 0, p);
            lam = mulp(num, inv_mod(addp(a.y, a.y, p), p), p);
        } else {
            lam = mulp(subp(b.y, a.y, p), inv_mod(subp(b.x, a.x, p), p), p);
        }
        let x3 = subp(subp(mulp(lam, lam, p), a.x, p), b.x, p);
        let y3 = subp(mulp(lam, subp(a.x, x3, p), p), a.y, p);
        Pt { x: x3, y: y3, inf: false }
    }
    fn mul(&mut self, mut k: u64, base0: Pt, p: u64) -> Pt {
        let mut r = Pt { x: 0, y: 0, inf: true };
        let mut base = base0;
        while k > 0 {
            if k & 1 == 1 { r = self.add(r, base, p); }
            base = self.add(base, base, p);
            k >>= 1;
        }
        r
    }
}
#[derive(Clone, Copy)]
struct Pt { x: u64, y: u64, inf: bool }

struct Walker {
    x: u64, y: u64, a: u64, b: u64,
    steps: u64, hn: u32, hist: [u64; HD],
    ovr: i32, lastesc: u64, after: bool, bx: u64, bnext: u64,
}

fn canon(x: u64, y: u64, a: u64, b: u64, c: &Curve) -> (u64, u64, u64, u64) {
    let p = c.p; let r = c.r;
    let x1 = x;
    let x2 = mulp(c.beta, x, p);
    let x3 = mulp(c.beta, x2, p);
    let (mut bx, k) = if x1 <= x2 && x1 <= x3 { (x1, 0u32) } else if x2 <= x3 { (x2, 1u32) } else { (x3, 2u32) };
    let mut ny = if y == 0 { 0 } else { p - y };
    let mut flip = false;
    if ny < y { flip = true; } else { ny = y; }
    let _ = &mut bx;
    let lam2 = mulr(c.lam, c.lam, r);
    let u = match k { 0 => 1u64, 1 => c.lam, _ => lam2 };
    let (mut na, mut nb) = (a, b);
    if k != 0 { na = mulr(a, u, r); nb = mulr(b, u, r); }
    if flip {
        if na != 0 { na = r - na; }
        if nb != 0 { nb = r - nb; }
    }
    (bx, ny, na, nb)
}

struct Rng(u64);
impl Rng {
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0
    }
}

#[inline(always)]
fn jsel(x_plain: u64) -> usize {
    let c: u64 = 0x9E3779B97F4A7C15;
    let v = ((x_plain.wrapping_mul(c)) >> 32).wrapping_mul(NJ as u64);
    (v >> 32) as usize
}

#[derive(Clone, Copy)]
struct OutRow { b: u32, w: u32, ci: u32, inst: u32, n: u64, k: u64, ok: u32, adds: u64, ops: u64, dps: u64, restarts: u64, aborts: u64, useless: u64, ab0: u64, solved: u32 }

fn restart_walker(wk: &mut Walker, rng: &mut Rng, pgen: Pt, q: Pt, c: &Curve, ops: &mut G6Ops) {
    let r = c.r;
    loop {
        let a0 = 1 + rng.next() % (r - 1);
        let b0 = 1 + rng.next() % (r - 1);
        let pa = ops.mul(a0, pgen, c.p);
        let pbp = ops.mul(b0, q, c.p);
        let s = ops.add(pa, pbp, c.p);
        if s.inf { continue; }
        let (x, y, a, b) = canon(s.x, s.y, a0, b0, c);
        wk.x = x; wk.y = y; wk.a = a; wk.b = b;
        wk.steps = 0; wk.hn = 0; wk.hist = [0; HD]; wk.ovr = -1; wk.lastesc = 0; wk.after = false;
        wk.bx = x; wk.bnext = 1;
        return;
    }
}

fn run_job(job: &Job, c: &Curve, seed: u64) -> OutRow {
    let p = c.p; let r = c.r;
    let pgen = Pt { x: c.px, y: c.py, inf: false };
    let mut ops = G6Ops { n: 0 };
    // Q = [n]P (instance generation not counted)
    let mut tmpops = G6Ops { n: 0 };
    let q = tmpops.mul(job.n, pgen, p);
    // jump table: 256 linear combinations a_j P + b_j Q
    let mut jst = seed ^ 0x4A554D50A5A5A5A5;
    let mut jx = [0u64; NJ]; let mut jy = [0u64; NJ]; let mut ja = [0u64; NJ]; let mut jb = [0u64; NJ];
    for j in 0..NJ {
        let a0 = 1 + splitmix_next(&mut jst) % (r - 1);
        let b0 = 1 + splitmix_next(&mut jst) % (r - 1);
        let pa = ops.mul(a0, pgen, p);
        let pb = ops.mul(b0, q, p);
        let s = ops.add(pa, pb, p);
        ja[j] = a0; jb[j] = b0; jx[j] = s.x; jy[j] = s.y;
    }
    // walker RNG stream
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(12345));
    for _ in 0..10 { rng.next(); }
    let mut ws: Vec<Walker> = (0..W).map(|_| Walker { x: 0, y: 0, a: 0, b: 0, steps: 0, hn: 0, hist: [0; HD], ovr: -1, lastesc: 0, after: false, bx: 0, bnext: 1 }).collect();
    let mut restarts: u64 = 0;
    for i in 0..W {
        restart_walker(&mut ws[i], &mut rng, pgen, q, c, &mut ops);
        restarts += 1;
    }
    let mut table: HashMap<(u64, u64), (u64, u64)> = HashMap::new();
    let dp_mask: u64 = (1u64 << job.db) - 1;
    let maxlen: u64 = 40u64 << job.db;
    let cap: u64 = (30.0 * (r as f64).sqrt()) as u64;
    let mut adds: u64 = 0;
    let mut dps: u64 = 0; let mut aborts: u64 = 0; let mut useless: u64 = 0; let mut ab0: u64 = 0;
    let mut solved = false; let mut kfound: u64 = 0;
    let mut idxs = [0usize; W];
    let mut nums = [1u64; W];
    let mut pref = [1u64; W + 1];
    let mut invdx = [0u64; W];
    let mut skip = [false; W];
    while !solved && adds.saturating_add(11 * restarts) < cap {
        // choose jump indices and differences
        for i in 0..W {
            let j = if ws[i].ovr >= 0 { ws[i].ovr as usize } else { jsel(ws[i].x) };
            idxs[i] = j;
            let dx = subp(jx[j], ws[i].x, p);
            if dx == 0 { skip[i] = true; nums[i] = 1; } else { skip[i] = false; nums[i] = dx; }
            pref[i + 1] = mulp(pref[i], nums[i], p);
        }
        let mut invall = inv_mod(pref[W], p);
        for i in (0..W).rev() {
            invdx[i] = mulp(invall, pref[i], p);
            invall = mulp(invall, nums[i], p);
        }
        for i in 0..W {
            if solved { break; }
            ws[i].ovr = -1;
            if skip[i] {
                ab0 += 1;
                restart_walker(&mut ws[i], &mut rng, pgen, q, c, &mut ops);
                restarts += 1;
                continue;
            }
            let j = idxs[i];
            let lam = mulp(subp(jy[j], ws[i].y, p), invdx[i], p);
            let x3 = subp(subp(mulp(lam, lam, p), ws[i].x, p), jx[j], p);
            let y3 = subp(mulp(lam, subp(ws[i].x, x3, p), p), ws[i].y, p);
            let a3 = { let s = ws[i].a + ja[j]; if s >= r { s - r } else { s } };
            let b3 = { let s = ws[i].b + jb[j]; if s >= r { s - r } else { s } };
            let (cx, cy, ca, cb) = canon(x3, y3, a3, b3, c);
            // shift history (x only): hist[0] becomes old x
            let oldx = ws[i].x;
            for qidx in (1..HD).rev() { ws[i].hist[qidx] = ws[i].hist[qidx - 1]; }
            ws[i].hist[0] = oldx;
            if ws[i].hn < HD as u32 { ws[i].hn += 1; }
            ws[i].x = cx; ws[i].y = cy; ws[i].a = ca; ws[i].b = cb; ws[i].steps += 1;
            // DP check
            if (cx & dp_mask) == 0 {
                dps += 1;
                let key = (cx, cy);
                if let Some(&(ta, tb)) = table.get(&key) {
                    let da = { let v = ta + r - ws[i].a; if v >= r { v - r } else { v } };
                    let dbv = { let v = ws[i].b + r - tb; if v >= r { v - r } else { v } };
                    if dbv != 0 {
                        let cand = mulr(da, inv_mod(dbv, r), r);
                        let chk = tmpops.mul(cand, pgen, p);
                        if !chk.inf && chk.x == q.x && chk.y == q.y {
                            solved = true; kfound = cand; break;
                        }
                    }
                    useless += 1;
                    restart_walker(&mut ws[i], &mut rng, pgen, q, c, &mut ops);
                    restarts += 1;
                    continue;
                } else {
                    table.insert(key, (ws[i].a, ws[i].b));
                    ws[i].steps = 0; ws[i].hn = 0; ws[i].bx = cx; ws[i].bnext = 1; ws[i].hist = [0; HD];
                }
            }
            // cycle detection lags 2..12
            let mut k = 0u32;
            let hn = ws[i].hn;
            for kk in 2..=HD as u32 {
                if kk <= hn && ws[i].hist[(kk - 1) as usize] == cx { k = kk; break; }
            }
            if k != 0 {
                ws[i].lastesc = ws[i].steps;
                ws[i].ovr = ((idxs[i] + 1) % NJ) as i32; // deterministic index+1 escape
                ws[i].hn = 0; ws[i].bx = ws[i].x; ws[i].bnext = ws[i].steps + 1;
                continue;
            }
            if ws[i].steps > maxlen {
                aborts += 1;
                restart_walker(&mut ws[i], &mut rng, pgen, q, c, &mut ops);
                restarts += 1;
            }
        }
        adds += W as u64;
    }
    let ok = if solved && kfound == job.n { 1 } else { 0 };
    OutRow { b: job.b, w: job.w, ci: job.ci, inst: job.inst, n: job.n, k: if solved { kfound } else { 0 }, ok, adds, ops: ops.n, dps, restarts, aborts, useless, ab0, solved: if solved { 1 } else { 0 } }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves_t1973.txt".into());
    let jobs_path = args.get(2).cloned().unwrap_or_else(|| "jobs_new_t1973.tsv".into());
    let out_path = args.get(3).cloned().unwrap_or_else(|| "g6_new_t1973.tsv".into());
    let max_jobs: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(usize::MAX);
    let nthreads: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(20);
    let seed_salt: u64 = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(0);
    let txt = fs::read_to_string(&curves_path).unwrap();
    let mut curves: Vec<Curve> = Vec::new();
    for line in txt.lines() {
        let line = line.trim(); if line.is_empty() || line.starts_with('#') { continue; }
        let v: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        curves.push(Curve { b: v[0] as u32, p: v[1], bcoef: v[2], r: v[3], px: v[4], py: v[5], beta: v[6], lam: v[7] });
    }
    let jt = fs::read_to_string(&jobs_path).unwrap();
    let mut jobs: Vec<Job> = Vec::new();
    for line in jt.lines() {
        let line = line.trim(); if line.is_empty() { continue; }
        let v: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        jobs.push(Job { b: v[0] as u32, w: v[1] as u32, ci: v[2] as u32, inst: v[3] as u32, n: v[4], db: v[5] as u32 });
    }
    if jobs.len() > max_jobs { jobs.truncate(max_jobs); }
    let jobs = Arc::new(jobs);
    let curves = Arc::new(curves);
    let next = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();
    for _t in 0..nthreads {
        let jobs = Arc::clone(&jobs); let curves = Arc::clone(&curves); let next = Arc::clone(&next);
        handles.push(thread::spawn(move || {
            let mut out: Vec<OutRow> = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= jobs.len() { break; }
                let j = jobs[i];
                let c = curves[if j.b == 40 { j.ci as usize } else { 8 + j.ci as usize }];
                // Pre-registered fresh seed rule: SplitMix64 hash of the (b, w, curve, inst) key and salt.
                let raw = (1973u64 * 1000003 + (j.b as u64) * 7919 + (j.ci as u64) * 131071 + (j.w as u64) * 1009 + (j.inst as u64) * 101) & MASK;
                let mut z = raw ^ seed_salt;
                z = z.wrapping_add(GOLD);
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
                let seed = z ^ (z >> 31);
                let r = run_job(&j, &c, seed);
                out.push(r);
            }
            out
        }));
    }
    let mut rows: Vec<OutRow> = Vec::new();
    for h in handles { rows.extend(h.join().unwrap()); }
    rows.sort_by_key(|r| (r.b, r.w, r.ci, r.inst));
    let f = fs::File::create(&out_path).unwrap();
    let mut bw = BufWriter::new(f);
    writeln!(bw, "b\tw\tci\tinst\tn\tk\tok\tsolved\tadds\tops\tdps\trestarts\taborts\tuseless\tab0").unwrap();
    for r in &rows {
        writeln!(bw, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", r.b, r.w, r.ci, r.inst, r.n, r.k, r.ok, r.solved, r.adds, r.ops, r.dps, r.restarts, r.aborts, r.useless, r.ab0).unwrap();
    }
    bw.flush().unwrap();
    println!("wrote {} rows to {}", rows.len(), out_path);
    for b in [40u32, 48u32] {
        let rs: Vec<&OutRow> = rows.iter().filter(|r| r.b == b).collect();
        if rs.is_empty() { continue; }
        let solved = rs.iter().filter(|r| r.solved == 1).count();
        let okc = rs.iter().filter(|r| r.ok == 1).count();
        let mean_walk = rs.iter().map(|r| r.adds as f64).sum::<f64>() / rs.len() as f64;
        let mean_ops = rs.iter().map(|r| r.ops as f64).sum::<f64>() / rs.len() as f64;
        let cg = ((mean_walk + mean_ops) as f64) / (curves.iter().filter(|c| c.b == b).map(|c| c.r as f64).sum::<f64>() / 8.0).sqrt();
        println!("b={} rows={} solved={} ok={} mean_walk={:.1} mean_ops={:.1} mean_total={:.1} cG6={:.4}", b, rs.len(), solved, okc, mean_walk, mean_ops, mean_walk+mean_ops, cg);
    }
}
