// Fresh self-contained G6 class-walk engine for T-1970 (written from scratch).
// A = 6 canonical representative modulo mu_6; lambda/unit scalar tracking;
// J random jumps; class-functional index+1 escape for cycles of lag 2..4;
// lock-step w walkers sharing distinguished-point tables; walkers continue
// after every DP, so trajectories are independent of DB.
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const SENT: u64 = u64::MAX;

#[derive(Clone, Copy)]
struct Curve {
    p: u64,
    r: u64,
    beta: u64,
    beta2: u64,
    lam: u64,
    lam2: u64,
    px: u64,
    py: u64,
}

#[derive(Clone, Copy)]
struct Pt {
    x: u64,
    y: u64,
    ga: u64,
}

#[inline(always)]
fn addm(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline(always)]
fn subm(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

#[inline(always)]
fn mulm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % (p as u128)) as u64
}

fn powm(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r: u64 = 1;
    while e != 0 {
        if e & 1 != 0 {
            r = mulm(r, a, p);
        }
        a = mulm(a, a, p);
        e >>= 1;
    }
    r
}

#[inline(always)]
fn invm(a: u64, p: u64) -> u64 {
    powm(a, p - 2, p)
}

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
struct Rng {
    s: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Rng { s: if seed == 0 { 0x123456789abcdef0 } else { seed } }
    }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.s = self.s.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn below(&mut self, n: u64) -> u64 {
        ((self.next() as u128 * n as u128) >> 64) as u64
    }
    #[inline(always)]
    fn nonzero(&mut self, n: u64) -> u64 {
        let v = self.below(n);
        if v == 0 { 1 } else { v }
    }
}

fn ec_add(pa: Option<(u64, u64)>, qa: Option<(u64, u64)>, p: u64) -> Option<(u64, u64)> {
    if pa.is_none() { return qa; }
    if qa.is_none() { return pa; }
    let (x1, y1) = pa.unwrap();
    let (x2, y2) = qa.unwrap();
    if x1 == x2 {
        if (y1 + y2) % p == 0 {
            return None;
        }
        let num = ((3u128 * x1 as u128 * x1 as u128) % p as u128) as u64;
        let den = ((2u128 * y1 as u128) % p as u128) as u64;
        let mu = mulm(num, invm(den, p), p);
        let x3 = subm(subm(mulm(mu, mu, p), x1, p), x2, p);
        let y3 = subm(mulm(mu, subm(x1, x3, p), p), y1, p);
        Some((x3, y3))
    } else {
        let mu = mulm(subm(y2, y1, p), invm(subm(x2, x1, p), p), p);
        let x3 = subm(subm(mulm(mu, mu, p), x1, p), x2, p);
        let y3 = subm(mulm(mu, subm(x1, x3, p), p), y1, p);
        Some((x3, y3))
    }
}

fn ec_mul(k: u64, pt: (u64, u64), p: u64) -> Option<(u64, u64)> {
    if k == 0 {
        return None;
    }
    let mut res: Option<(u64, u64)> = None;
    let mut acc: Option<(u64, u64)> = Some(pt);
    let mut e = k;
    while e != 0 {
        if e & 1 != 0 {
            res = ec_add(res, acc, p);
        }
        acc = ec_add(acc, acc, p);
        e >>= 1;
    }
    res
}

#[inline(always)]
fn canonical_raw(x: u64, y: u64, c: &Curve, half_p: u64) -> (u64, u64, usize, bool) {
    let x1 = mulm(x, c.beta, c.p);
    let x2 = mulm(x, c.beta2, c.p);
    let (xc, i) = if x1 < x && x1 <= x2 {
        (x1, 1usize)
    } else if x2 < x && x2 < x1 {
        (x2, 2usize)
    } else {
        (x, 0usize)
    };
    let neg = y > half_p;
    let yc = if neg { c.p - y } else { y };
    (xc, yc, i, neg)
}

#[inline(always)]
fn unit_for(c: &Curve, i: usize, neg: bool) -> u64 {
    let lp = match i { 0 => 1u64, 1 => c.lam, _ => c.lam2 };
    if neg { c.r - lp } else { lp }
}

struct Walker {
    x: u64,
    y: u64,
    a: u64,
    b: u64,
    hist: [u64; 4],
    tortoise_x: u64,
    brent_power: u64,
    brent_lam: u64,
    force_escape: bool,
    dp10: bool,
    dp14: bool,
}

struct Config {
    curves_path: String,
    out_path: String,
    trials: usize,
    ws: Vec<usize>,
    jmax: usize,
    cap_mult: u64,
    threads: usize,
    seed: u64,
    escape: bool,
    db10: u32,
    db14: u32,
    tstart: usize,
}

fn parse_args() -> Config {
    let mut cfg = Config {
        curves_path: "curves40.txt".to_string(),
        out_path: "rows.csv".to_string(),
        trials: 600,
        ws: vec![2, 4, 8, 16, 32, 64, 128, 256],
        jmax: 256,
        cap_mult: 256,
        threads: 20,
        seed: 19702026,
        escape: true,
        db10: 10,
        db14: 14,
        tstart: 0,
    };
    for a in env::args().skip(1) {
        if let Some((k, v)) = a.split_once('=') {
            match k {
                "curves" => cfg.curves_path = v.to_string(),
                "out" => cfg.out_path = v.to_string(),
                "trials" => cfg.trials = v.parse().unwrap(),
                "ws" => cfg.ws = v.split(',').map(|x| x.parse().unwrap()).collect(),
                "J" => cfg.jmax = v.parse().unwrap(),
                "capmult" => cfg.cap_mult = v.parse().unwrap(),
                "threads" => cfg.threads = v.parse().unwrap(),
                "seed" => cfg.seed = v.parse().unwrap(),
                "escape" => cfg.escape = v != "0",
                "warm" => {}
                "db10" => cfg.db10 = v.parse().unwrap(),
                "db14" => cfg.db14 = v.parse().unwrap(),
                "tstart" => cfg.tstart = v.parse().unwrap(),
                _ => {}
            }
        }
    }
    cfg
}

fn load_curves(path: &str) -> Vec<Curve> {
    let f = File::open(path).expect("open curves");
    let mut out = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let s = line.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let v: Vec<u64> = s.split_whitespace().map(|z| z.parse::<u64>().unwrap()).collect();
        // p b r beta lam beta2 lam2 px py
        out.push(Curve {
            p: v[0], r: v[2], beta: v[3], lam: v[4],
            beta2: v[5], lam2: v[6], px: v[7], py: v[8],
        });
    }
    out
}

fn build_jumps(c: &Curve, jmax: usize, curve_idx: usize, master_seed: u64) -> Vec<Pt> {
    let mut rng = Rng::new(mix64(master_seed ^ ((curve_idx as u64 + 1).wrapping_mul(0x100000001b3)) ^ 0x4a554d5053));
    let mut jumps = Vec::with_capacity(jmax);
    for _ in 0..jmax {
        let ga = rng.nonzero(c.r);
        let q = ec_mul(ga, (c.px, c.py), c.p).expect("jump nonzero");
        jumps.push(Pt { x: q.0, y: q.1, ga });
    }
    jumps
}

struct Row {
    trial: usize,
    curve: usize,
    w: usize,
    adds10: u64,
    adds14: u64,
    rounds10: u64,
    rounds14: u64,
    k10: u64,
    k14: u64,
    ok10: u8,
    ok14: u8,
    dpv10: u64,
    dpv14: u64,
    coll10: u64,
    coll14: u64,
    esc10: u64,
    esc14: u64,
    cap_hit: u8,
    tsize14: u64,
    unpaid14: u64,
    unpaid10: u64,
    zero14_before: u64,
    dp14_hits: u64,
    dp14_first_hits: u64,
    tsize10: u64,
}

fn run_trial(trial: usize, w: usize, curves: &[Curve], jumps_all: &[Vec<Pt>], cfg: &Config) -> Row {
    let curve_idx = trial % curves.len();
    let c = &curves[curve_idx];
    let jumps = &jumps_all[curve_idx];
    let p = c.p;
    let r = c.r;
    let half_p = (p - 1) / 2;

    let mut trng = Rng::new(mix64(cfg.seed ^ ((trial as u64 + 1).wrapping_mul(0x9ddfea08eb382d69)) ^ 0x544152474554));
    let n = trng.nonzero(r);
    let qpt = ec_mul(n, (c.px, c.py), p).expect("Q nonzero");

    let mask10: u64 = (1u64 << cfg.db10) - 1;
    let mask14: u64 = (1u64 << cfg.db14) - 1;
    let sqrt_r = (r as f64).sqrt().ceil() as u64;
    let cap_rounds = cfg.cap_mult.saturating_mul(sqrt_r);

    let mut walkers: Vec<Walker> = Vec::with_capacity(w);
    for i in 0..w {
        let mut rng = Rng::new(mix64(
            cfg.seed ^ 0x57414c4b4552
                ^ ((trial as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15))
                ^ ((i as u64 + 1).wrapping_mul(0xd1b54a32d192ed03))
        ));
        let a0 = rng.below(r);
        let b0 = rng.nonzero(r);
        let s0 = ((a0 as u128 + (b0 as u128 * n as u128) % r as u128) % r as u128) as u64;
        let p0 = ec_mul(s0, (c.px, c.py), p).expect("start nonzero");
        let (xc, yc, ci, neg) = canonical_raw(p0.0, p0.1, c, half_p);
        let u = unit_for(c, ci, neg);
        let a = mulm(u, a0, r);
        let b = mulm(u, b0, r);
        walkers.push(Walker {
            x: xc, y: yc, a, b, hist: [SENT; 4],
            tortoise_x: xc, brent_power: 1, brent_lam: 0, force_escape: false,
            dp10: false, dp14: false,
        });
    }

    let mut map10: HashMap<u64, (u64, u64)> = HashMap::with_capacity(2048);
    let mut map14: HashMap<u64, (u64, u64)> = HashMap::with_capacity(256);
    let mut solved10 = false;
    let mut solved14 = false;
    let mut k10: u64 = 0;
    let mut k14: u64 = 0;
    let mut rounds10: u64 = 0;
    let mut rounds14: u64 = 0;
    let mut dpv10: u64 = 0;
    let mut dpv14: u64 = 0;
    let mut coll10: u64 = 0;
    let mut coll14: u64 = 0;
    let mut esc10: u64 = 0;
    let mut esc14: u64 = 0;
    let mut unpaid14_at: u64 = 0;
    let mut unpaid10_at: u64 = 0;
    let mut zero14_before: u64 = 0;
    let mut dp14_hits_round: u64 = 0;
    let mut dp14_first_hits_round: u64 = 0;
    let mut tsize14: u64 = 0;
    let mut tsize10: u64 = 0;

    let mut idxs: Vec<usize> = vec![0; w];
    let mut denoms: Vec<u64> = vec![0; w];
    let mut pref: Vec<u64> = vec![1; w + 1];
    let mut invs: Vec<u64> = vec![0; w];
    let mut escaped: Vec<bool> = vec![false; w];
    let mut prefix_data: Vec<u64> = vec![1; w];

    for round in 1..=cap_rounds {
        if solved10 && solved14 { break; }
        dp14_hits_round = 0;
        dp14_first_hits_round = 0;
        for i in 0..w {
            let wk = &mut walkers[i];
            let mut idx = (mix64(wk.x) as usize) & (cfg.jmax - 1);
            let mut esc = false;
            if cfg.escape {
                let x = wk.x;
                let lag_hit = (wk.hist[1] != SENT && wk.hist[1] == x)
                    || (wk.hist[2] != SENT && wk.hist[2] == x)
                    || (wk.hist[3] != SENT && wk.hist[3] == x);
                if lag_hit || wk.force_escape {
                    idx = (idx + 1) & (cfg.jmax - 1);
                    esc = true;
                }
                wk.force_escape = false;
            }
            escaped[i] = esc;
            idxs[i] = idx;
            let jp = &jumps[idx];
            let d = subm(jp.x, wk.x, p);
            denoms[i] = d;
            prefix_data[i] = if d == 0 { 1 } else { d };
        }
        let mut acc: u64 = 1;
        pref[0] = 1;
        for i in 0..w {
            acc = mulm(acc, prefix_data[i], p);
            pref[i + 1] = acc;
        }
        let mut inv_acc = invm(acc, p);
        for i in (0..w).rev() {
            invs[i] = mulm(inv_acc, pref[i], p);
            inv_acc = mulm(inv_acc, prefix_data[i], p);
        }

        for i in 0..w {
            let wk = &mut walkers[i];
            let oldx = wk.x;
            let oldy = wk.y;
            let idx = idxs[i];
            let jp = &jumps[idx];
            let (x3, y3): (u64, u64);
            let mut extra_ga: u64 = 0;
            if denoms[i] != 0 {
                let mu = mulm(subm(jp.y, oldy, p), invs[i], p);
                x3 = subm(subm(mulm(mu, mu, p), oldx, p), jp.x, p);
                y3 = subm(mulm(mu, subm(oldx, x3, p), p), oldy, p);
            } else if jp.y == oldy {
                let x2 = mulm(oldx, oldx, p);
                let num = ((3u128 * x2 as u128) % p as u128) as u64;
                let den = ((2u128 * oldy as u128) % p as u128) as u64;
                let mu = mulm(num, invm(den, p), p);
                x3 = subm(subm(mulm(mu, mu, p), oldx, p), oldx, p);
                y3 = subm(mulm(mu, subm(oldx, x3, p), p), oldy, p);
            } else {
                x3 = jp.x;
                y3 = jp.y;
                extra_ga = jp.ga;
            }
            wk.hist[3] = wk.hist[2];
            wk.hist[2] = wk.hist[1];
            wk.hist[1] = wk.hist[0];
            wk.hist[0] = oldx;

            let x1 = mulm(x3, c.beta, p);
            let x2c = mulm(x3, c.beta2, p);
            let (xc, ci): (u64, usize);
            if x1 < x3 && x1 <= x2c {
                xc = x1; ci = 1;
            } else if x2c < x3 && x2c < x1 {
                xc = x2c; ci = 2;
            } else {
                xc = x3; ci = 0;
            }
            let neg = y3 > half_p;
            let yc = if neg { p - y3 } else { y3 };
            let unit = unit_for(c, ci, neg);
            let ga_eff = if extra_ga == 0 { jp.ga } else {
                ((jp.ga as u128 + extra_ga as u128) % r as u128) as u64
            };
            let aj = addm(wk.a, ga_eff, r);
            wk.x = xc;
            wk.y = yc;
            wk.a = mulm(unit, aj, r);
            wk.b = mulm(unit, wk.b, r);

            if cfg.escape {
                // Brent persisted across short-cycle escapes so long cycles are also caught.
                wk.brent_lam += 1;
                if xc == wk.tortoise_x {
                    // Long cycle detected by Brent: take an offset-1 escape next step.
                    wk.force_escape = true;
                    wk.tortoise_x = xc;
                    wk.brent_power = 1;
                    wk.brent_lam = 0;
                } else if wk.brent_lam == wk.brent_power {
                    wk.tortoise_x = xc;
                    wk.brent_power = wk.brent_power.saturating_mul(2);
                    wk.brent_lam = 0;
                }
            }
            if escaped[i] {
                if !solved10 { esc10 += 1; }
                if !solved14 { esc14 += 1; }
            }

            if !solved10 && (xc & mask10) == 0 {
                dpv10 += 1;
                wk.dp10 = true;
                if let Some(&(a1, b1)) = map10.get(&xc) {
                    coll10 += 1;
                    if b1 != wk.b {
                        let db = subm(wk.b, b1, r);
                        let da = subm(a1, wk.a, r);
                        let cand = mulm(da, invm(db, r), r);
                        if ec_mul(cand, (c.px, c.py), p) == Some(qpt) {
                            solved10 = true;
                            k10 = cand;
                            rounds10 = round;
                            tsize10 = map10.len() as u64;
                        }
                    }
                } else {
                    map10.insert(xc, (wk.a, wk.b));
                }
            }
            if !solved14 {
                if (xc & mask14) == 0 {
                    dpv14 += 1;
                    dp14_hits_round += 1;
                    if !wk.dp14 { dp14_first_hits_round += 1; }
                    wk.dp14 = true;
                    if let Some(&(a1, b1)) = map14.get(&xc) {
                        coll14 += 1;
                        if b1 != wk.b {
                            let db = subm(wk.b, b1, r);
                            let da = subm(a1, wk.a, r);
                            let cand = mulm(da, invm(db, r), r);
                            if ec_mul(cand, (c.px, c.py), p) == Some(qpt) {
                                solved14 = true;
                                k14 = cand;
                                rounds14 = round;
                                tsize14 = map14.len() as u64;
                            }
                        }
                    } else {
                        map14.insert(xc, (wk.a, wk.b));
                    }
                }
            } else if round == rounds14 && (xc & mask14) == 0 {
                // Same round after the solve: keep end-of-round owed-dp metrics exact.
                dp14_hits_round += 1;
                if !wk.dp14 { dp14_first_hits_round += 1; }
                wk.dp14 = true;
                dpv14 += 1;
            }
        }
        if solved14 && round == rounds14 {
            unpaid14_at = walkers.iter().filter(|z| !z.dp14).count() as u64;
            unpaid10_at = walkers.iter().filter(|z| !z.dp10).count() as u64;
            zero14_before = unpaid14_at + dp14_first_hits_round;
        }
        if solved10 && solved14 { break; }
    }
    let cap_hit = if solved10 && solved14 { 0u8 } else { 1u8 };
    let adds10 = if solved10 { rounds10 * w as u64 } else { 0 };
    let adds14 = if solved14 { rounds14 * w as u64 } else { 0 };
    let ok10 = if solved10 && k10 == n { 1 } else { 0 };
    let ok14 = if solved14 && k14 == n { 1 } else { 0 };
    Row {
        trial, curve: curve_idx, w,
        adds10, adds14, rounds10, rounds14, k10, k14, ok10, ok14,
        dpv10, dpv14, coll10, coll14, esc10, esc14, cap_hit,
        tsize14, unpaid14: unpaid14_at, unpaid10: unpaid10_at,
        zero14_before, dp14_hits: dp14_hits_round, dp14_first_hits: dp14_first_hits_round,
        tsize10,
    }
}

fn main() {
    let cfg = Arc::new(parse_args());
    let curves = Arc::new(load_curves(&cfg.curves_path));
    let mut jumps_all = Vec::new();
    for (ci, c) in curves.iter().enumerate() {
        jumps_all.push(build_jumps(c, cfg.jmax, ci, cfg.seed));
    }
    let jumps_all = Arc::new(jumps_all);
    let mut tasks: Vec<(usize, usize)> = Vec::new();
    for &w in &cfg.ws {
        for t in cfg.tstart..(cfg.tstart + cfg.trials) {
            tasks.push((w, t));
        }
    }
    let total = tasks.len();
    let tasks = Arc::new(tasks);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, Row)>();
    let mut handles = Vec::new();
    for _ in 0..cfg.threads.max(1) {
        let cfg = Arc::clone(&cfg);
        let curves = Arc::clone(&curves);
        let jumps_all = Arc::clone(&jumps_all);
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= tasks.len() { break; }
            let (w, t) = tasks[idx];
            let row = run_trial(t, w, &curves, &jumps_all, &cfg);
            tx.send((idx, row)).unwrap();
        }));
    }
    drop(tx);
    let mut rows: Vec<Option<Row>> = (0..total).map(|_| None).collect();
    for (idx, row) in rx {
        rows[idx] = Some(row);
    }
    for h in handles { h.join().unwrap(); }

    let f = File::create(&cfg.out_path).expect("create out");
    let mut out = BufWriter::new(f);
    writeln!(out, "trial,curve,w,adds10,adds14,rounds10,rounds14,k10,k14,ok10,ok14,dpv10,dpv14,coll10,coll14,esc10,esc14,cap_hit,tsize10,tsize14,unpaid14,unpaid10,zero14_before,dp14_hits,dp14_first_hits").unwrap();
    for opt in rows {
        let rw = opt.unwrap();
        writeln!(out, "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            rw.trial, rw.curve, rw.w, rw.adds10, rw.adds14, rw.rounds10, rw.rounds14,
            rw.k10, rw.k14, rw.ok10, rw.ok14, rw.dpv10, rw.dpv14, rw.coll10, rw.coll14,
            rw.esc10, rw.esc14, rw.cap_hit, rw.tsize10, rw.tsize14, rw.unpaid14, rw.unpaid10,
            rw.zero14_before, rw.dp14_hits, rw.dp14_first_hits).unwrap();
    }
    eprintln!("done rows={}", total);
}
