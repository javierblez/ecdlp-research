// Algebraic 2-cycle trap detector for T-1956, computed from (J, ca, cb, r, lam) only.
// It enumerates every natural two-cycle with indices (j,k) and canonicalisation units
// (u,v) in mu6, then checks whether a forced (used+1) escape from either point lands
// back on the pair {s,t}. No walk simulation or label input is used.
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
fn powm(mut a: u64, mut e: u64, r: u64) -> u64 {
    let mut x = 1u64;
    while e != 0 { if e & 1 != 0 { x = mulm(x, a, r); } a = mulm(a, a, r); e >>= 1; }
    x
}
#[inline(always)]
fn invm(a: u64, r: u64) -> u64 { powm(a, r - 2, r) }

#[inline(always)]
fn canon_val(s: u64, r: u64, lam: u64, lam2: u64) -> u64 {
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

fn detect(ca: u64, cb: u64, r: u64, lam: u64, jmax: usize) -> (u8, u64) {
    let lam2 = mulm(lam, lam, r);
    let offs = build_offsets(ca, cb, r, jmax);
    let mask = (jmax - 1) as u64;
    let neg = |x: u64| if x == 0 { 0 } else { r - x };
    let units = [1u64, neg(1), lam, neg(lam), lam2, neg(lam2)];
    // Precompute inverse of (1 - u*v) for all unit pairs where nonzero.
    let mut invden = [[0u64; 6]; 6];
    let mut valid = [[false; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            let den = (1u64 + r - mulm(units[i], units[j], r)) % r;
            if den != 0 { invden[i][j] = invm(den, r); valid[i][j] = true; }
        }
    }
    let mut hits: u64 = 0;
    let mut found: u8 = 0;
    for i in 0..6 {
        let u = units[i];
        for k in 0..jmax {
            let ck = offs[k];
            for j in 0..jmax {
                if i == 0 && j == 0 { continue; } // u=v=1 has uv=1 and needs special case
                let cj = offs[j];
                for v_idx in 0..6 {
                    if u == units[v_idx] && u == 1 { continue; } // u*v=1 generic skip below
                    if !valid[i][v_idx] { continue; }
                    let v = units[v_idx];
                    let uv = mulm(u, v, r);
                    // s = v*(u*cj + ck) / (1 - uv)
                    let ucj = mulm(u, cj, r);
                    let num = mulm(v, (ucj + ck) % r, r);
                    let s = mulm(num, invden[i][v_idx], r);
                    let t = mulm(u, (s + cj) % r, r);
                    if s == t { continue; }
                    if (mix64(s) & mask) != j as u64 { continue; }
                    if (mix64(t) & mask) != k as u64 { continue; }
                    if canon_val((s + cj) % r, r, lam, lam2) != t { continue; }
                    if canon_val((t + ck) % r, r, lam, lam2) != s { continue; }
                    // Trap: an escape from s (arrival used k, forced k+1) or from t
                    // (arrival used j, forced j+1) lands back on {s,t}.
                    let yk = canon_val((s + offs[(k + 1) & (mask as usize)]) % r, r, lam, lam2);
                    let yj = canon_val((t + offs[(j + 1) & (mask as usize)]) % r, r, lam, lam2);
                    if yk == s || yk == t || yj == s || yj == t {
                        found = 1;
                        hits += 1;
                        // keep scanning for diagnostic count? break to save time
                        return (found, hits);
                    }
                }
            }
        }
    }
    let _ = hits;
    (found, hits)
}

fn main() {
    let mut inp = "scalar_full.csv".to_string();
    let mut out = "detect_out.csv".to_string();
    let mut threads = 20usize;
    for a in env::args().skip(1) {
        if let Some((k, v)) = a.split_once('=') {
            match k { "in" => inp = v.to_string(), "out" => out = v.to_string(), "threads" => threads = v.parse().unwrap(), _ => {} }
        }
    }
    let f = File::open(&inp).expect("open input");
    let mut header = String::new();
    BufReader::new(f).read_line(&mut header).unwrap();
    let lines: Vec<String> = BufReader::new(File::open(&inp).unwrap()).lines().skip(1).map(|x| x.unwrap()).collect();
    let tasks = Arc::new(lines);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, u8, f64, usize, usize, usize)>();
    let mut handles = Vec::new();
    for _ in 0..threads {
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= tasks.len() { break; }
            let line = &tasks[idx];
            let v: Vec<&str> = line.split(',').collect();
            let curve: usize = v[0].parse().unwrap();
            let jmax: usize = v[1].parse().unwrap();
            let table: usize = v[2].parse().unwrap();
            let ca: u64 = v[3].parse().unwrap();
            let cb: u64 = v[4].parse().unwrap();
            let r: u64 = v[5].parse().unwrap();
            let lam: u64 = v[6].parse().unwrap();
            let a_eff: f64 = v[10].parse().unwrap();
            let (flag, _) = detect(ca, cb, r, lam, jmax);
            tx.send((idx, flag, a_eff, curve, jmax, table)).unwrap();
        }));
    }
    drop(tx);
    let n = tasks_len(&handles);
    let _ = n;
    let mut rows: Vec<(usize, u8, f64, usize, usize, usize)> = Vec::new();
    for z in rx { rows.push(z); }
    rows.sort_by_key(|x| x.0);
    for h in handles { h.join().unwrap(); }
    let of = File::create(&out).expect("create out");
    let mut w = BufWriter::new(of);
    writeln!(w, "curve,J,table,a_eff,label,detect").unwrap();
    for (_, flag, a_eff, curve, jmax, table) in rows {
        let label = if a_eff < 5.0 { 1 } else { 0 };
        writeln!(w, "{},{},{},{:.6},{},{}", curve, jmax, table, a_eff, label, flag).unwrap();
    }
}

fn tasks_len(_h: &[thread::JoinHandle<()>]) -> usize { 0 }
