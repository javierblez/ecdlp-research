// Fresh scalar G6 class-walk engine for T-1956 (index+1 uses previous used jump + 1).
// Classes are mu6 orbits in Z_r under s -> +/-lambda^i s; canonical representative is
// the minimum numeric value in the six-element orbit. Jump offsets c_j are derived
// deterministically from table seeds (ca, cb); the natural jump index is a splitmix64
// hash of the canonical scalar. On a repeat at lag 2..12 the forced index is
// (last used index + 1) mod J and detection history resets to the escape source state.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const M1: u64 = 0x9e3779b97f4a7c15;
const M2: u64 = 0xd1b54a32d192ed03;
const M3: u64 = 0x94d049bb133111eb;
const M4: u64 = 0xbf58476d1ce4e5b9;
const M5: u64 = 0xdb4f0b9175ae2165;
const M6: u64 = 0xa0761d6478bd642f;
const CA_CONST: u64 = 0x63615f73656564; // 'ca_seed'
const CB_CONST: u64 = 0x63625f73656564; // 'cb_seed'

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(M1);
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}

#[inline(always)]
fn mulm(a: u64, b: u64, r: u64) -> u64 {
    ((a as u128 * b as u128) % (r as u128)) as u64
}

#[inline(always)]
fn canon(s: u64, r: u64, lam: u64, lam2: u64) -> u64 {
    let a = mulm(s, lam, r);
    let b = mulm(s, lam2, r);
    let mut m = if s == 0 { 0 } else { std::cmp::min(s, r - s) };
    let na = if a == 0 { 0 } else { std::cmp::min(a, r - a) };
    let nb = if b == 0 { 0 } else { std::cmp::min(b, r - b) };
    if na < m { m = na; }
    if nb < m { m = nb; }
    m
}

#[derive(Clone, Copy)]
struct Curve { r: u64, lam: u64, lam2: u64 }

fn load_curves(path: &str) -> Vec<Curve> {
    let f = File::open(path).expect("open curves");
    let mut out = Vec::new();
    for line in BufReader::new(f).lines() {
        let s = line.unwrap();
        let s = s.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let v: Vec<u64> = s.split_whitespace().map(|x| x.parse().unwrap()).collect();
        // file columns: idx r lam beta
        out.push(Curve { r: v[1], lam: v[2], lam2: mulm(v[2], v[2], v[1]) });
    }
    out
}

fn table_seeds(seed: u64, curve: usize, jmax: usize, table: usize) -> (u64, u64) {
    let base = seed
        ^ ((curve as u64 + 1).wrapping_mul(M1))
        ^ ((jmax as u64).wrapping_mul(M2))
        ^ ((table as u64 + 1).wrapping_mul(M3));
    let ca = mix64(base ^ CA_CONST);
    let cb = mix64(base.rotate_left(23) ^ CB_CONST);
    (ca, cb)
}

fn offsets_from_seeds(c: &Curve, ca: u64, cb: u64, jmax: usize, out: &mut [u64]) {
    for j in 0..jmax {
        let h1 = mix64(ca ^ (j as u64 + 1).wrapping_mul(M5));
        let h2 = mix64(cb ^ (j as u64 + 1).wrapping_mul(M6));
        let mut v = (h1 ^ h2) % c.r;
        if v == 0 { v = 1; }
        out[j] = v;
    }
}

struct Row {
    start_id: usize,
    curve: usize,
    jmax: usize,
    table: usize,
    ca: u64,
    cb: u64,
    r: u64,
    lam: u64,
    steps: u64,
    lag2: u64,
    escapes: u64,
    a_eff: f64,
    label: u8,
    lag_hist: [u64; 12],
    lag_ge2: u64,
}

fn run_one(seed: u64, curve_idx: usize, c: &Curve, jmax: usize, table: usize, start_id: usize, steps: u64) -> Row {
    let (ca, cb) = table_seeds(seed, curve_idx, jmax, table);
    let mut offs = vec![0u64; jmax];
    offsets_from_seeds(c, ca, cb, jmax, &mut offs);
    let mask = (jmax - 1) as u64;
    let s0raw = mix64(ca ^ cb.rotate_left(17) ^ 0x5354415254 ^ ((start_id as u64).wrapping_mul(0x9e3779b97f4a7c15)));
    let s0 = canon(1 + (s0raw % (c.r - 1)), c.r, c.lam, c.lam2);
    let mut s = s0;
    let mut hist = [0u64; 12];
    let mut hist_len: usize = 0;
    let mut last_idx: usize = 0;
    let mut lag2: u64 = 0;
    let mut escapes: u64 = 0;
    let mut lag_hist = [0u64; 12];
    let mut lag_ge2: u64 = 0;
    for _ in 0..steps {
        let mut found_lag: usize = 0;
        let lim = if hist_len < 12 { hist_len } else { 12 };
        // hist[0] is lag 1, hist[1] is lag 2, ...; smallest lag >= 2 first
        for l in 2..=lim {
            if hist[l - 1] == s { found_lag = l; break; }
        }
        let idx: usize;
        if found_lag != 0 {
            idx = (last_idx + 1) & (mask as usize);
            escapes += 1;
            let l = found_lag;
            lag_hist[l - 1] += 1;
            lag_ge2 += 1;
            if l == 2 { lag2 += 1; }
        } else {
            idx = (mix64(s) & mask) as usize;
        }
        let sum = if s >= c.r - offs[idx] { s - (c.r - offs[idx]) } else { s + offs[idx] };
        let next_s = canon(sum, c.r, c.lam, c.lam2);
        if found_lag != 0 {
            // Reset detection history to the escape source state only.
            hist_len = 1;
            hist[0] = s;
        } else {
            let newlen = if hist_len < 12 { hist_len + 1 } else { 12 };
            for k in (1..newlen).rev() { hist[k] = hist[k - 1]; }
            hist[0] = s;
            hist_len = newlen;
        }
        last_idx = idx;
        s = next_s;
    }
    let a_eff = if lag2 > 0 { (steps as f64) / ((jmax as f64) * (lag2 as f64)) } else { 999.0 };
    let label = if a_eff < 5.0 { 1u8 } else { 0u8 };
    Row { start_id, curve: curve_idx, jmax, table, ca, cb, r: c.r, lam: c.lam, steps, lag2,
          escapes, a_eff, label, lag_hist, lag_ge2 }
}

fn main() {
    let mut out_path = "scalar_runs.csv".to_string();
    let mut curves_path = "curves44.txt".to_string();
    let mut steps: u64 = 4_000_000;
    let mut tables: usize = 20;
    let mut starts: usize = 1;
    let mut jvals = vec![64usize, 256usize];
    let mut seed: u64 = 19562026;
    let mut threads: usize = 20;
    for a in env::args().skip(1) {
        if let Some((k, v)) = a.split_once('=') {
            match k {
                "out" => out_path = v.to_string(),
                "curves" => curves_path = v.to_string(),
                "steps" => steps = v.parse().unwrap(),
                "tables" => tables = v.parse().unwrap(),
                "starts" => starts = v.parse().unwrap(),
                "Js" => jvals = v.split(',').map(|x| x.parse().unwrap()).collect(),
                "seed" => seed = v.parse().unwrap(),
                "threads" => threads = v.parse().unwrap(),
                _ => {}
            }
        }
    }
    let curves = Arc::new(load_curves(&curves_path));
    let mut tasks = Vec::new();
    for &j in &jvals {
        for ci in 0..curves.len() {
            for t in 0..tables {
                for sid in 0..starts { tasks.push((ci, j, t, sid)); }
            }
        }
    }
    let total = tasks.len();
    let tasks = Arc::new(tasks);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, Row)>();
    let mut handles = Vec::new();
    for _ in 0..threads {
        let curves = Arc::clone(&curves);
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= tasks.len() { break; }
            let (ci, j, t, sid) = tasks[idx];
            let row = run_one(seed, ci, &curves[ci], j, t, sid, steps);
            tx.send((idx, row)).unwrap();
        }));
    }
    drop(tx);
    let mut rows: Vec<Option<Row>> = (0..total).map(|_| None).collect();
    for (idx, r) in rx { rows[idx] = Some(r); }
    for h in handles { h.join().unwrap(); }
    let f = File::create(&out_path).expect("create out");
    let mut w = BufWriter::new(f);
    writeln!(w, "start,curve,J,table,ca,cb,r,lam,steps,lag2,escapes,a_eff,label,lag_ge2,lag_hist").unwrap();
    for opt in rows {
        let x = opt.unwrap();
        let hist: Vec<String> = x.lag_hist.iter().map(|v| v.to_string()).collect();
        writeln!(w, "{},{},{},{},{},{},{},{},{},{},{},{:.6},{},{},{}", x.start_id, x.curve, x.jmax, x.table,
                 x.ca, x.cb, x.r, x.lam, x.steps, x.lag2, x.escapes, x.a_eff, x.label,
                 x.lag_ge2, hist.join(":")).unwrap();
    }
    eprintln!("done rows={}", total);
}
