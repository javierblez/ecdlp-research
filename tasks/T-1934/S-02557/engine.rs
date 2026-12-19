// Fresh negation-map (A=2) class-walk rho engine for T-1934.
// State classes are +/- scalar classes in Z_r; canonical representative is the
// minimum numeric value c = min(s, r-s). Jump offsets are random scalars mod r;
// natural jump index is splitmix64(c) mod J. A lag 2..12 history window detects
// cycles; random-different escape chooses a random jump index different from the
// natural one and resets history to the escape source state. The engine logs
// eligible additions and lag-2 entries by age since the previous escape (0 = no
// prior escape, 1 = step immediately after escape, ..., 16 = pooled >=16), runs
// w lock-step walkers with a shared DP table, and verifies every recovered scalar.
use std::collections::HashMap;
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
fn negm(a: u64, r: u64) -> u64 { if a == 0 { 0 } else { r - a } }

#[inline(always)]
fn next_rng(s: &mut u64) -> u64 {
    *s = s.wrapping_add(M1);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}

struct Walker {
    s: u64,
    a: u64,
    b: u64,
    hist: [u64; 12],
    hist_len: usize,
    has_esc: bool,
    age: u32,
    rng: u64,
}

struct Row {
    J: usize,
    curve: usize,
    target: usize,
    n: u64,
    k: u64,
    adds: u64,
    escapes: u64,
    dpcount: u64,
    solved: u8,
    eligible: [u64; 18],
    entries: [u64; 18],
}

fn run_instance(seed: u64, J: usize, curve_idx: usize, r: u64, target_idx: usize, w: usize, db: u32) -> Row {
    // Target secret n depends only on (curve, target), independent of J.
    let n = 1 + (mix64(seed ^ 0x544152474554 ^ ((curve_idx as u64 + 1).wrapping_mul(M1))
        ^ ((target_idx as u64 + 1).wrapping_mul(M2))) % (r - 1));
    // Jump table for this curve and J (same across targets of the curve).
    let tseed = mix64(seed ^ 0x4a554d5053 ^ ((curve_idx as u64 + 1).wrapping_mul(M3))
        ^ ((J as u64).wrapping_mul(M4)));
    let mut offs = vec![0u64; J];
    for j in 0..J {
        let mut c = mix64(tseed ^ ((j as u64 + 1).wrapping_mul(M5))) % r;
        if c == 0 { c = 1; }
        offs[j] = c;
    }
    let mask = (J - 1) as u64;
    let half = r / 2;
    let mut walkers: Vec<Walker> = Vec::with_capacity(w);
    for i in 0..w {
        let ws = mix64(seed ^ 0x57414c4b4552 ^ ((curve_idx as u64 + 1).wrapping_mul(M1))
            ^ ((target_idx as u64 + 1).wrapping_mul(M2)) ^ ((i as u64 + 1).wrapping_mul(M6)));
        let mut rng = ws;
        let a0 = next_rng(&mut rng) % r;
        let mut b0 = next_rng(&mut rng) % r;
        if b0 == 0 { b0 = 1; }
        let s0raw = (a0 as u128 + (b0 as u128 * n as u128) % r as u128) as u64 % r;
        let (mut s0, mut a, mut b) = (s0raw, a0, b0);
        if s0 > half { s0 = r - s0; a = negm(a, r); b = negm(b, r); }
        walkers.push(Walker { s: s0, a, b, hist: [0; 12], hist_len: 0, has_esc: false, age: 0, rng });
    }
    let mut table: HashMap<u64, (u64, u64)> = HashMap::with_capacity(4096);
    let mut eligible = [0u64; 18];
    let mut entries = [0u64; 18];
    let mut adds: u64 = 0;
    let mut escapes: u64 = 0;
    let mut dpcount: u64 = 0;
    let mut solved = false;
    let mut found_k: u64 = 0;
    let cap_adds = 100u64.saturating_mul((r as f64).sqrt().ceil() as u64);
    let dp_mask = (1u64 << db) - 1;
    // cap_adds is a generous global censor guard (expected solve near 0.9*sqrt(r) additions).
    let mut rounds: u64 = 0;
    'outer: while adds < cap_adds {
        for i in 0..w {
            let wk = &mut walkers[i];
            let bucket = if wk.has_esc { std::cmp::min(wk.age + 1, 17) as usize } else { 0usize };
            eligible[bucket] += 1;
            // find smallest lag 2..12 repeat of current class scalar
            let lim = if wk.hist_len < 12 { wk.hist_len } else { 12 };
            let mut lag: usize = 0;
            for l in 2..=lim {
                if wk.hist[l - 1] == wk.s { lag = l; break; }
            }
            if lag == 2 { entries[bucket] += 1; }
            let nat = (mix64(wk.s) & mask) as usize;
            let idx: usize;
            if lag != 0 {
                // random-different escape index
                let rr = next_rng(&mut wk.rng) % ((J - 1) as u64);
                idx = ((nat as u64 + 1 + rr) % (J as u64)) as usize;
                escapes += 1;
            } else {
                idx = nat;
            }
            let s_old = wk.s;
            let raw = if s_old >= r - offs[idx] { s_old + offs[idx] - r } else { s_old + offs[idx] };
            let a_raw = if wk.a >= r - offs[idx] { wk.a + offs[idx] - r } else { wk.a + offs[idx] };
            let mut s_new = raw;
            let mut a_new = a_raw;
            let mut b_new = wk.b;
            if s_new > half {
                s_new = r - s_new;
                a_new = negm(a_new, r);
                b_new = negm(b_new, r);
            }
            wk.s = s_new;
            wk.a = a_new;
            wk.b = b_new;
            if lag != 0 {
                // reset history to the escape source state
                wk.hist_len = 1;
                wk.hist[0] = s_old;
                wk.has_esc = true;
                wk.age = 0;
            } else {
                let newlen = if wk.hist_len < 12 { wk.hist_len + 1 } else { 12 };
                for kk in (1..newlen).rev() { wk.hist[kk] = wk.hist[kk - 1]; }
                wk.hist[0] = s_old;
                wk.hist_len = newlen;
                if wk.has_esc { wk.age += 1; }
            }
            adds += 1;
            if (s_new & dp_mask) == 0 {
                dpcount += 1;
                if let Some(&(a1, b1)) = table.get(&s_new) {
                    if b1 != b_new {
                        let dbv = if b_new >= b1 { b_new - b1 } else { b_new + r - b1 };
                        let dav = if a1 >= a_new { a1 - a_new } else { a1 + r - a_new };
                        let cand = mulm(dav, invm(dbv, r), r);
                        // Engine verification: candidate must equal the planted target scalar.
                        if cand == n {
                            solved = true;
                            found_k = cand;
                            break 'outer;
                        }
                    }
                } else {
                    table.insert(s_new, (a_new, b_new));
                }
            }
        }
        rounds += 1;
        let _ = rounds;
    }
    Row { J, curve: curve_idx, target: target_idx, n, k: found_k, adds, escapes, dpcount,
          solved: if solved { 1 } else { 0 }, eligible, entries }
}

fn main() {
    let mut curves_path = "curves44.txt".to_string();
    let mut out = "neg_age_rows.csv".to_string();
    let mut Js = vec![64usize, 256usize, 1024usize];
    let mut targets = 10usize;
    let mut w = 16usize;
    let mut db: u32 = 8;
    let mut seed: u64 = 19342026;
    let mut threads = 20usize;
    for a in env::args().skip(1) {
        if let Some((k, v)) = a.split_once('=') {
            match k {
                "curves" => curves_path = v.to_string(),
                "out" => out = v.to_string(),
                "Js" => Js = v.split(',').map(|x| x.parse().unwrap()).collect(),
                "targets" => targets = v.parse().unwrap(),
                "w" => w = v.parse().unwrap(),
                "db" => db = v.parse().unwrap(),
                "seed" => seed = v.parse().unwrap(),
                "threads" => threads = v.parse().unwrap(),
                _ => {}
            }
        }
    }
    let f = File::open(&curves_path).expect("open curves");
    let mut rs: Vec<u64> = Vec::new();
    for line in BufReader::new(f).lines() {
        let s = line.unwrap();
        let s = s.trim();
        if s.is_empty() || s.starts_with('#') { continue; }
        let v: Vec<u64> = s.split_whitespace().map(|x| x.parse().unwrap()).collect();
        rs.push(v[1]);
    }
    let rs = Arc::new(rs);
    let mut tasks = Vec::new();
    for &j in &Js {
        for ci in 0..rs.len() {
            for t in 0..targets { tasks.push((j, ci, t)); }
        }
    }
    let total = tasks.len();
    let tasks = Arc::new(tasks);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, Row)>();
    let mut handles = Vec::new();
    for _ in 0..threads {
        let rs = Arc::clone(&rs);
        let tasks = Arc::clone(&tasks);
        let next = Arc::clone(&next);
        let tx = tx.clone();
        handles.push(thread::spawn(move || loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= tasks.len() { break; }
            let (j, ci, t) = tasks[idx];
            let row = run_instance(seed, j, ci, rs[ci], t, w, db);
            tx.send((idx, row)).unwrap();
        }));
    }
    drop(tx);
    let mut rows: Vec<Option<Row>> = (0..total).map(|_| None).collect();
    for (idx, row) in rx { rows[idx] = Some(row); }
    for h in handles { h.join().unwrap(); }
    let of = File::create(&out).expect("create out");
    let mut wr = BufWriter::new(of);
    write!(wr, "J,curve,target,n,k,adds,escapes,dpcount,solved").unwrap();
    for k in 0..18 { write!(wr, ",elig{}", k).unwrap(); }
    for k in 0..18 { write!(wr, ",ent{}", k).unwrap(); }
    writeln!(wr).unwrap();
    for opt in rows {
        let x = opt.unwrap();
        write!(wr, "{},{},{},{},{},{},{},{},{}", x.J, x.curve, x.target, x.n, x.k,
               x.adds, x.escapes, x.dpcount, x.solved).unwrap();
        for k in 0..18 { write!(wr, ",{}", x.eligible[k]).unwrap(); }
        for k in 0..18 { write!(wr, ",{}", x.entries[k]).unwrap(); }
        writeln!(wr).unwrap();
    }
    eprintln!("done rows={}", total);
}
