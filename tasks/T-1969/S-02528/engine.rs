// Fresh stdlib-only Rust engine for T-1969:
// order-6 class walk (A=6) on 40-bit j=0 curves, J=256 jumps, w=16 walkers,
// deterministic class-functional index+1 escape, DP bits DB in {7,10,12,14}.
// All randomness is deterministic from (curve, target, role); no DB enters any seed.
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

const KEY: u64 = 0x4821_D00D_1969;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
#[inline(always)]
fn next64(st: &mut u64) -> u64 {
    *st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *st;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[inline(always)]
fn mulmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}
#[inline(always)]
fn addmod(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}
#[inline(always)]
fn submod(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}
#[inline(always)]
fn inv_mod(a: u64, p: u64) -> u64 {
    // extended Euclid in i128; a in [1,p)
    let mut t: i128 = 0;
    let mut newt: i128 = 1;
    let mut r: i128 = p as i128;
    let mut newr: i128 = a as i128;
    while newr != 0 {
        let q = r / newr;
        let tmp_t = t - q * newt; t = newt; newt = tmp_t;
        let tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if t < 0 { t += p as i128; }
    t as u64
}

#[derive(Clone, Copy)]
struct Curve {
    p: u64, b: u64, r: u64, beta: u64, lam: u64, lam2: u64,
    px: u64, py: u64,
    ns: [u64; 11],
    sqrtr: f64,
    den: f64, // sqrt(pi/12)*sqrt(r)
}

#[derive(Clone, Copy)]
struct Pt { x: u64, y: u64 }

#[inline(always)]
fn pt_add(a: Pt, b: Pt, p: u64) -> Option<Pt> {
    let (x1, y1, x2, y2) = (a.x, a.y, b.x, b.y);
    if x1 == x2 {
        if (y1 + y2) % p == 0 { return None; }
        // doubling
        let num = (3u128 * x1 as u128 * x1 as u128 % p as u128) as u64;
        let den = (2u128 * y1 as u128 % p as u128) as u64;
        if den == 0 { return None; }
        let m = mulmod(num, inv_mod(den, p), p);
        let x3 = submod(submod(mulmod(m, m, p), x1, p), x2, p);
        let y3 = submod(mulmod(m, submod(x1, x3, p), p), y1, p);
        return Some(Pt { x: x3, y: y3 });
    }
    let dx = submod(x2, x1, p);
    let dy = submod(y2, y1, p);
    let m = mulmod(dy, inv_mod(dx, p), p);
    let x3 = submod(submod(mulmod(m, m, p), x1, p), x2, p);
    let y3 = submod(mulmod(m, submod(x1, x3, p), p), y1, p);
    Some(Pt { x: x3, y: y3 })
}

#[inline(always)]
fn pt_double(a: Pt, p: u64) -> Option<Pt> { pt_add(a, a, p) }

fn pt_mul(mut k: u64, p: Pt, modp: u64) -> Option<Pt> {
    let mut res: Option<Pt> = None;
    let mut base: Option<Pt> = Some(p);
    while k > 0 {
        if k & 1 == 1 {
            res = match (res, base) {
                (None, b) => b,
                (Some(r), Some(b)) => pt_add(r, b, modp),
                _ => None,
            };
            if res.is_none() && k > 1 { /* handled by caller */ }
        }
        k >>= 1;
        if k > 0 {
            base = match base { Some(b) => pt_double(b, modp), None => None };
        }
    }
    res
}

#[inline(always)]
fn canon(x: u64, y: u64, c: &Curve) -> (u64, u64, u64) {
    // returns (xc, yc, unit scalar multiplier mod r)
    let x2 = mulmod(c.beta, x, c.p);
    let beta2 = mulmod(c.beta, c.beta, c.p);
    let x3 = mulmod(beta2, x, c.p);
    let (xc, k) = if x <= x2 && x <= x3 { (x, 0usize) }
        else if x2 <= x3 { (x2, 1usize) } else { (x3, 2usize) };
    let (yc, neg) = if y == 0 { (0u64, false) } else {
        let ny = c.p - y;
        if y < ny { (y, false) } else { (ny, true) }
    };
    let ubase = match k { 0 => 1u64, 1 => c.lam, _ => c.lam2 };
    let u = if neg { c.r - ubase } else { ubase };
    (xc, yc, u)
}

#[inline(always)]
fn jump_index(xc: u64, yc: u64, jseed: u64) -> usize {
    let h = mix64(xc ^ mix64(yc ^ jseed));
    (h as usize) & 255
}

struct Walker {
    pt: Pt,
    a: u64,
    b: u64,
    idx: usize,
    ring: [(u64, u64); 4],
    rcount: usize,
    since_dp: u64,
    escape_pending: bool,
    restart_serial: u64,
}

#[derive(Clone, Copy)]
struct Row {
    db: u32, emode: u32, inst: u32, curve: u32, tgt: u32,
    ok: u32, solved: u32, k: u64, adds: u64, dps: u64, entries: u64,
    useless: u64, escapes: u64, capped: u64, restarts: u64, degen: u64,
}

fn target_scalar(c: &Curve, t: u32) -> u64 {
    let ns = c.ns[(t % 11) as usize];
    let v = (ns as u128 + 1_000_003u128 * ((t / 11) as u128) + 7919u128 * (t as u128)) % ((c.r - 1) as u128);
    1 + v as u64
}

fn restart_a(c_idx: u32, t: u32, walker: usize, serial: u64) -> u64 {
    let seed = KEY ^ ((c_idx as u64) << 44) ^ ((t as u64) << 20) ^ ((walker as u64) << 12) ^ (serial << 1) ^ 0x52455354;
    mix64(seed)
}

fn run_instance(c_idx: u32, t: u32, c: &Curve, db: u32, w: usize, row_emode: u32) -> Row {
    // jump table (independent of DB)
    let mut jst = mix64(KEY ^ ((c_idx as u64) << 40) ^ ((t as u64) << 12) ^ 0x4A554D50);
    let mut d = [0u64; 256];
    let mut jpts = [Pt { x: 0, y: 0 }; 256];
    for i in 0..256 {
        d[i] = 1 + (next64(&mut jst) % (c.r - 1));
        let pt = pt_mul(d[i], Pt { x: c.px, y: c.py }, c.p).expect("jump point");
        jpts[i] = pt;
    }
    // target Q = [n]P
    let n = target_scalar(c, t);
    let q = pt_mul(n, Pt { x: c.px, y: c.py }, c.p).expect("Q");
    // starts
    let mut sst = mix64(KEY ^ ((c_idx as u64) << 40) ^ ((t as u64) << 12) ^ 0x53544152);
    let mut walkers: Vec<Walker> = Vec::with_capacity(w);
    let pgen = Pt { x: c.px, y: c.py };
    for j in 0..w {
        let a = next64(&mut sst) % c.r;
        let mut pt = pt_add(pt_mul(a, pgen, c.p).unwrap(), q, c.p).unwrap();
        let (xc, yc, u) = canon(pt.x, pt.y, c);
        pt = Pt { x: xc, y: yc };
        let aa = mulmod(u, a, c.r);
        let bb = u % c.r;
        walkers.push(Walker { pt, a: aa, b: bb, idx: 0, ring: [(0, 0); 4], rcount: 0, since_dp: 0, escape_pending: false, restart_serial: 0 });
        let _ = j;
    }
    let mut table: HashMap<(u64, u64), (u64, u64)> = HashMap::new();
    let trail_cap: u64 = 8u64 << db;
    let dp_mask: u64 = (1u64 << db) - 1;
    let censor_cap: u64 = (30.0 * (c.r as f64 / 6.0).sqrt()) as u64;
    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut entries: u64 = 0;
    let mut useless: u64 = 0;
    let mut escapes: u64 = 0;
    let mut capped: u64 = 0;
    let mut restarts: u64 = 0;
    let mut degen: u64 = 0;
    let mut solved = false;
    let mut k_found: u64 = 0;
    let mut ok = 0u32;
    let jseed = mix64(KEY ^ ((c_idx as u64) << 32) ^ (t as u64) ^ 0x4A534545);
    // initial jump indices computed on first step
    'outer: while adds < censor_cap {
        for j in 0..w {
            let wlk = &mut walkers[j];
            let mut idx = jump_index(wlk.pt.x, wlk.pt.y, jseed);
            if wlk.escape_pending {
                idx = (idx + 1) & 255;
                wlk.escape_pending = false;
            }
            // add jump point
            let np = match pt_add(wlk.pt, jpts[idx], c.p) {
                Some(p) => p,
                None => {
                    // degenerate sum to infinity: restart walker
                    degen += 1;
                    let a = restart_a(c_idx, t, j, wlk.restart_serial) % c.r;
                    wlk.restart_serial += 1;
                    let np0 = pt_add(pt_mul(a, pgen, c.p).unwrap(), q, c.p).unwrap();
                    let (xc, yc, u) = canon(np0.x, np0.y, c);
                    wlk.pt = Pt { x: xc, y: yc };
                    wlk.a = mulmod(u, a, c.r);
                    wlk.b = u % c.r;
                    wlk.ring = [(0, 0); 4]; wlk.rcount = 0; wlk.since_dp = 0; wlk.escape_pending = false;
                    adds += 1;
                    if adds >= censor_cap { break 'outer; }
                    continue;
                }
            };
            let a_sum = { let s = wlk.a + d[idx]; if s >= c.r { s - c.r } else { s } };
            let (xc, yc, u) = canon(np.x, np.y, c);
            wlk.pt = Pt { x: xc, y: yc };
            wlk.a = mulmod(u, a_sum, c.r);
            wlk.b = mulmod(u, wlk.b, c.r);
            adds += 1;
            wlk.since_dp += 1;
            // cycle detection at lags 2..4
            let mut cyc = false;
            if wlk.rcount >= 2 && (wlk.ring[1] == (xc, yc)) { cyc = true; }
            if wlk.rcount >= 3 && (wlk.ring[2] == (xc, yc)) { cyc = true; }
            if wlk.rcount >= 4 && (wlk.ring[3] == (xc, yc)) { cyc = true; }
            wlk.ring[3] = wlk.ring[2]; wlk.ring[2] = wlk.ring[1]; wlk.ring[1] = wlk.ring[0]; wlk.ring[0] = (xc, yc);
            if wlk.rcount < 4 { wlk.rcount += 1; }
            if cyc { escapes += 1; wlk.escape_pending = true; }
            if (xc & dp_mask) == 0 {
                dps += 1;
                wlk.since_dp = 0;
                if let Some(&(ak, bk)) = table.get(&(xc, yc)) {
                    if bk != wlk.b {
                        // solve n = (ak - a) / (b - bk) mod r
                        let num = submod(ak, wlk.a, c.r);
                        let den = submod(wlk.b, bk, c.r);
                        let nrec = mulmod(num, inv_mod(den, c.r), c.r);
                        // verify [nrec]P == Q
                        if let Some(qq) = pt_mul(nrec, pgen, c.p) {
                            if qq.x == q.x && qq.y == q.y {
                                solved = true; k_found = nrec; ok = 1;
                                break 'outer;
                            } else {
                                ok = 2; // verification failure sentinel
                            }
                        } else {
                            ok = 2;
                        }
                        // if verification failed, treat as useless and continue
                        useless += 1;
                    } else {
                        useless += 1;
                    }
                } else {
                    table.insert((xc, yc), (wlk.a, wlk.b));
                    entries += 1;
                }
            } else if wlk.since_dp >= trail_cap {
                // cap restart of this walker
                capped += 1; restarts += 1;
                let a = restart_a(c_idx, t, j, wlk.restart_serial) % c.r;
                wlk.restart_serial += 1;
                let np0 = pt_add(pt_mul(a, pgen, c.p).unwrap(), q, c.p).unwrap();
                let (xc2, yc2, u2) = canon(np0.x, np0.y, c);
                wlk.pt = Pt { x: xc2, y: yc2 };
                wlk.a = mulmod(u2, a, c.r);
                wlk.b = u2 % c.r;
                wlk.ring = [(0, 0); 4]; wlk.rcount = 0; wlk.since_dp = 0; wlk.escape_pending = false;
            }
            if adds >= censor_cap { break 'outer; }
        }
    }
    Row { db, emode: row_emode, inst: 0, curve: c_idx, tgt: t, ok, solved: if solved {1} else {0}, k: k_found,
        adds, dps, entries, useless, escapes, capped, restarts, degen }
}

fn load_curves(path: &str) -> Vec<Curve> {
    let data = std::fs::read_to_string(path).expect("curves file");
    let mut out = Vec::new();
    for line in data.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') { continue; }
        let v: Vec<u64> = line.split_whitespace().map(|s| s.parse::<u64>().unwrap()).collect();
        if v.len() < 18 { continue; }
        let (p, b, r, beta, lam, px, py) = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
        let lam2 = (r - 1 - lam) % r; // lam^2 = -1 - lam mod r
        let mut ns = [0u64; 11];
        for i in 0..11 { ns[i] = v[7 + i]; }
        let sqrtr = (r as f64).sqrt();
        let den = (std::f64::consts::PI / 12.0).sqrt() * sqrtr;
        out.push(Curve { p, b, r, beta, lam, lam2, px, py, ns, sqrtr, den });
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    // usage: engine <curves.txt> <tpc> <dbs_csv> <walkers> <threads> <out_tsv> [max_instances]
    let curves_path = args.get(1).cloned().unwrap_or_else(|| "curves40.txt".into());
    let tpc: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(125);
    let dbs: Vec<u32> = args.get(3).map(|s| s.split(',').map(|x| x.parse().unwrap()).collect()).unwrap_or_else(|| vec![7, 10, 12, 14]);
    let w: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(16);
    let threads: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(20);
    let out_path = args.get(6).cloned().unwrap_or_else(|| "rows.tsv".into());
    let curves = Arc::new(load_curves(&curves_path));
    let ncurves = curves.len();
    let total_inst = ncurves * tpc as usize;
    let max_inst: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(total_inst).min(total_inst);
    let next = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();
    for _th in 0..threads {
        let curves = Arc::clone(&curves);
        let next = Arc::clone(&next);
        let dbs = dbs.clone();
        handles.push(thread::spawn(move || {
            let mut rows: Vec<Row> = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= max_inst { break; }
                let c_idx = (i / tpc as usize) as u32;
                let t = (i % tpc as usize) as u32;
                let c = &curves[c_idx as usize];
                for &db in &dbs {
                    let mut r = run_instance(c_idx, t, c, db, w, 1);
                    r.inst = i as u32;
                    rows.push(r);
                }
            }
            rows
        }));
    }
    let mut all: Vec<Row> = Vec::new();
    for h in handles { all.extend(h.join().unwrap()); }
    all.sort_by_key(|r| (r.db, r.inst));
    let f = File::create(&out_path).expect("create out");
    let mut bw = BufWriter::new(f);
    writeln!(bw, "DB\temode\ti\tcurve\ttgt\tok\tsolved\tk\tadds\tdps\tentries\tuseless\tescapes\tcapped\trestarts\tdegen").unwrap();
    for r in &all {
        writeln!(bw, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", r.db, r.emode, r.inst, r.curve, r.tgt, r.ok, r.solved, r.k, r.adds, r.dps, r.entries, r.useless, r.escapes, r.capped, r.restarts, r.degen).unwrap();
    }
    bw.flush().unwrap();
    // summary per DB
    for &db in &dbs {
        let rs: Vec<&Row> = all.iter().filter(|r| r.db == db).collect();
        let solved = rs.iter().filter(|r| r.solved == 1).count();
        let okc = rs.iter().filter(|r| r.ok == 1).count();
        let cap = rs.iter().filter(|r| r.solved == 0).count();
        let mut costs: Vec<f64> = Vec::new();
        let mut raw: Vec<f64> = Vec::new();
        for r in &rs {
            let c = &curves[r.curve as usize];
            costs.push(r.adds as f64 / c.den);
            raw.push(r.adds as f64 / c.sqrtr);
        }
        let mean = costs.iter().sum::<f64>() / costs.len().max(1) as f64;
        let var = costs.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / costs.len().max(1) as f64;
        let sd = var.sqrt();
        let rawmean = raw.iter().sum::<f64>() / raw.len().max(1) as f64;
        println!("DB {} n {} solved {} ok {} unsolved {} norm_mean {:.4} norm_sd {:.4} cv {:.4} raw_mean_over_sqrtr {:.4}", db, rs.len(), solved, okc, cap, mean, sd, sd / mean, rawmean);
    }
}
