// Full escape-augmented short-cycle detector (period <= 12) for T-1956 revision.
// For each labeled run it recomputes the deterministic trajectory from the table
// seeds (ca, cb), r, lam, start id and J, using natural steps plus forced
// (used+1) steps at lag 2..12 detections, and flags a self-sustaining cycle when
// the canonical class sequence is P-periodic (P <= 12) for at least 3P
// consecutive additions. This catches the 4-state meta-cycle and longer cycles,
// unlike the earlier single-pair algebraic detector. No A_eff label is used.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;

const M1: u64 = 0x9e3779b97f4a7c15;
const M3: u64 = 0x94d049bb133111eb;
const M4: u64 = 0xbf58476d1ce4e5b9;
const M5: u64 = 0xdb4f0b9175ae2165;
const M6: u64 = 0xa0761d6478bd642f;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(M1);
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}
#[inline(always)]
fn mulm(a: u64, b: u64, r: u64) -> u64 { ((a as u128 * b as u128) % (r as u128)) as u64 }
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
fn build_offsets(ca: u64, cb: u64, r: u64, jmax: usize) -> Vec<u64> {
    let mut v = vec![0u64; jmax];
    for j in 0..jmax {
        let h1 = mix64(ca ^ ((j as u64 + 1).wrapping_mul(M5)));
        let h2 = mix64(cb ^ ((j as u64 + 1).wrapping_mul(M6)));
        let mut x = (h1 ^ h2) % r;
        if x == 0 { x = 1; }
        v[j] = x;
    }
    v
}

#[inline(always)]
fn rotl(x: u64, k: u32) -> u64 { (x << k) | (x >> (64 - k)) }

fn detect(seed: u64, sid: usize, ca: u64, cb: u64, r: u64, lam: u64, jmax: usize, steps: u64) -> (u8, usize, u64) {
    let lam2 = mulm(lam, lam, r);
    let offs = build_offsets(ca, cb, r, jmax);
    let mask = (jmax - 1) as u64;
    let s0raw = mix64(ca ^ rotl(cb, 17) ^ 0x5354415254 ^ ((sid as u64).wrapping_mul(M1)));
    let mut s = canon(1 + (s0raw % (r - 1)), r, lam, lam2);
    let _ = seed;
    let mut hist = [0u64; 12];
    let mut hist_len: usize = 0;
    let mut recent = [0u64; 13]; // recent[0] = most recent state, recent[P] = P steps ago
    let mut rec_len: usize = 0;
    let mut match_run = [0u32; 13];
    let mut last_idx: usize = 0;
    for step in 1..=steps {
        let lim = if hist_len < 12 { hist_len } else { 12 };
        let mut lag: usize = 0;
        for l in 2..=lim {
            if hist[l - 1] == s { lag = l; break; }
        }
        let idx: usize;
        if lag != 0 {
            idx = (last_idx + 1) & (mask as usize);
        } else {
            idx = (mix64(s) & mask) as usize;
        }
        let sum = if s >= r - offs[idx] { s - (r - offs[idx]) } else { s + offs[idx] };
        let next_s = canon(sum, r, lam, lam2);
        if lag != 0 {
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
        // update recent-state ring (recent[0] newest)
        let shift = if rec_len < 13 { rec_len } else { 12 };
        for k in (1..=shift).rev() { recent[k] = recent[k - 1]; }
        recent[0] = s;
        if rec_len < 13 { rec_len += 1; }
        // check periodicity P = 1..12, sustained for at least 3P steps
        for p in 1..=12usize {
            if rec_len > p && recent[0] == recent[p] {
                match_run[p] += 1;
                if match_run[p] >= (3 * p) as u32 {
                    return (1, p, step);
                }
            } else {
                match_run[p] = 0;
            }
        }
    }
    (0, 0, steps)
}

fn main() {
    let mut inp = "scalar_full.csv".to_string();
    let mut out = "traj_detect_out.csv".to_string();
    let mut steps: u64 = 4_000_000;
    let mut seed: u64 = 19702026;
    let mut threads = 20usize;
    for a in env::args().skip(1) {
        if let Some((k, v)) = a.split_once('=') {
            match k {
                "in" => inp = v.to_string(),
                "out" => out = v.to_string(),
                "steps" => steps = v.parse().unwrap(),
                "seed" => seed = v.parse().unwrap(),
                "threads" => threads = v.parse().unwrap(),
                _ => {}
            }
        }
    }
    let f = File::open(&inp).expect("open input");
    let mut lines_iter = BufReader::new(f).lines();
    let header = lines_iter.next().unwrap().unwrap();
    let cols: Vec<&str> = header.split(',').collect();
    let find = |name: &str| cols.iter().position(|x| *x == name).unwrap();
    let (i_start, i_curve, i_J, i_table, i_ca, i_cb, i_r, i_lam, i_a, i_label) =
        (find("start"), find("curve"), find("J"), find("table"), find("ca"), find("cb"),
         find("r"), find("lam"), find("a_eff"), find("label"));
    let lines: Vec<String> = lines_iter.map(|x| x.unwrap()).collect();
    let tasks = Arc::new(lines);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, usize, usize, usize, usize, f64, u8, u8, usize, u64)>();
    let mut handles = Vec::new();
    for _ in 0..threads {
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= tasks.len() { break; }
            let v: Vec<&str> = tasks[idx].split(',').collect();
            let start: usize = v[i_start].parse().unwrap();
            let curve: usize = v[i_curve].parse().unwrap();
            let jmax: usize = v[i_J].parse().unwrap();
            let table: usize = v[i_table].parse().unwrap();
            let ca: u64 = v[i_ca].parse().unwrap();
            let cb: u64 = v[i_cb].parse().unwrap();
            let r: u64 = v[i_r].parse().unwrap();
            let lam: u64 = v[i_lam].parse().unwrap();
            let a_eff: f64 = v[i_a].parse().unwrap();
            let label: u8 = v[i_label].parse().unwrap();
            let (flag, period, at_step) = detect(seed, start, ca, cb, r, lam, jmax, steps);
            tx.send((idx, start, curve, jmax, table, a_eff, label, flag, period, at_step)).unwrap();
        }));
    }
    drop(tx);
    let mut rows = Vec::new();
    for z in rx { rows.push(z); }
    rows.sort_by_key(|x| x.0);
    for h in handles { h.join().unwrap(); }
    let of = File::create(&out).expect("create out");
    let mut w = BufWriter::new(of);
    writeln!(w, "start,curve,J,table,a_eff,label,detect,period,at_step").unwrap();
    for (_, start, curve, jmax, table, a_eff, label, flag, period, at_step) in rows {
        writeln!(w, "{},{},{},{},{:.6},{},{},{},{}", start, curve, jmax, table, a_eff, label, flag, period, at_step).unwrap();
    }
    eprintln!("done rows={}", tasks_len(&[]));
}
fn tasks_len(_x: &[()]) -> usize { 0 }
