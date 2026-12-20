// T-2368: Multi-threaded 4-mode scalar-class Pollard rho engine (W=16, J in {16, 32}, 28-bit).
// Modes (exact S-02961 / S-02970 / S-02974 / S-02978 walk semantics):
//   mode 0 (plain):    no negation, lag-2/3/4 escape (base + 1) & (J - 1)
//   mode 1 (neg_p1):   negation min(s, r-s), lag-2/3/4 escape (base + 1) & (J - 1)      [functional graph]
//   mode 2 (neg_half): negation min(s, r-s), lag-2/3/4 escape (base + J/2) & (J - 1)    [functional graph]
//   mode 3 (neg_ctr):  negation min(s, r-s), lag-2/3/4 escape via hash(rep, lag_events) [breaks merges]
// Compiles cleanly with zero external crates: rustc -O -C target-cpu=native t2368_engine.rs -o t2368_engine

use std::env;
use std::io::{self, BufRead, BufWriter, Write};
use std::sync::{Arc, Mutex};
use std::thread;

const W: usize = 16;

#[inline(always)]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline(always)]
fn addmod(a: u64, b: u64, r: u64) -> u64 {
    let s = a + b;
    if s >= r { s - r } else { s }
}

fn modinv(a: u64, modulus: u64) -> u64 {
    let mut t: i128 = 0;
    let mut newt: i128 = 1;
    let mut r: u64 = modulus;
    let mut newr: u64 = a % modulus;
    while newr != 0 {
        let q = r / newr;
        let tmp = t - (q as i128) * newt;
        t = newt;
        newt = tmp;
        let tmp2 = r - q * newr;
        r = newr;
        newr = tmp2;
    }
    debug_assert_eq!(r, 1);
    if t < 0 { t += modulus as i128; }
    t as u64
}

#[derive(Clone, Copy)]
struct Walker {
    s: u64,
    a: u64,
    b: u64,
    rng: u64,
    hist: [u64; 4],
    steps: u64,
}

#[inline(always)]
fn start_walker(w: &mut Walker, r: u64, n: u64) {
    w.rng = w.rng.wrapping_add(0x9e3779b97f4a7c15);
    w.a = 1 + splitmix64(w.rng) % (r - 2);
    w.rng = w.rng.wrapping_add(0x9e3779b97f4a7c15);
    w.b = 1 + splitmix64(w.rng) % (r - 2);
    w.s = ((w.a as u128 + (w.b as u128) * (n as u128)) % (r as u128)) as u64;
    w.steps = 0;
    w.hist = [u64::MAX; 4];
}

#[derive(Clone, Copy, Default)]
struct DpEntry {
    key: u64,
    a: u64,
    b: u64,
}

struct DpTable {
    entries: Vec<DpEntry>,
    touched: Vec<usize>,
    mask: usize,
}

impl DpTable {
    fn new(bits: u32) -> Self {
        let sz = 1usize << bits;
        Self { entries: vec![DpEntry::default(); sz], touched: Vec::with_capacity(4096), mask: sz - 1 }
    }
    #[inline(always)]
    fn clear(&mut self) {
        for &idx in &self.touched { self.entries[idx].key = 0; }
        self.touched.clear();
    }
    fn grow(&mut self) {
        let new_sz = self.entries.len() * 2;
        let new_mask = new_sz - 1;
        let mut new_entries = vec![DpEntry::default(); new_sz];
        let mut new_touched = Vec::with_capacity(self.touched.len() * 2);
        for &old_idx in &self.touched {
            let e = self.entries[old_idx];
            let rep = e.key - 1;
            let mut h = (splitmix64(rep ^ 0x4450) as usize) & new_mask;
            while new_entries[h].key != 0 { h = (h + 1) & new_mask; }
            new_entries[h] = e;
            new_touched.push(h);
        }
        self.entries = new_entries;
        self.touched = new_touched;
        self.mask = new_mask;
    }
    #[inline(always)]
    fn probe_or_insert(&mut self, rep: u64, a: u64, b: u64) -> Option<(u64, u64)> {
        if self.touched.len() * 2 >= self.entries.len() { self.grow(); }
        let target = rep + 1;
        let mut h = (splitmix64(rep ^ 0x4450) as usize) & self.mask;
        loop {
            let k = self.entries[h].key;
            if k == 0 {
                self.entries[h] = DpEntry { key: target, a, b };
                self.touched.push(h);
                return None;
            }
            if k == target { return Some((self.entries[h].a, self.entries[h].b)); }
            h = (h + 1) & self.mask;
        }
    }
}

#[derive(Clone, Copy)]
struct Job {
    idx: usize,
    ci: u32,
    ti: u32,
    r: u64,
    n: u64,
    seed: u64,
    j_size: usize,
    db: u32,
    mode: u8,
    cap_mult: f64,
}

#[derive(Clone, Copy, Default)]
struct RunResult {
    idx: usize,
    ci: u32,
    ti: u32,
    j_size: usize,
    db: u32,
    mode: u8,
    steps: u64,
    dps: u64,
    useless: u64,
    lag2: u64,
    lag3: u64,
    lag4: u64,
    capped: u64,
    trapped: u8,
    found: u8,
    k_ok: u8,
}

fn run_one(job: Job, dp: &mut DpTable) -> RunResult {
    dp.clear();
    let r = job.r;
    let n = job.n;
    let seed = job.seed;
    let mode = job.mode;
    let j_size = job.j_size;
    let log_j = j_size.trailing_zeros();
    let j_mask = j_size - 1;
    let j_half = j_size >> 1;
    let dpmask = (1u64 << job.db) - 1;
    let use_neg = mode != 0;

    let mut ja = [0u64; 64];
    let mut jb = [0u64; 64];
    let mut jd = [0u64; 64];
    for j in 0..j_size {
        let s = splitmix64(seed ^ (0x4a554d50u64.wrapping_add((j as u64).wrapping_mul(0x100000001b3))));
        ja[j] = 1 + splitmix64(s) % (r - 2);
        jb[j] = 1 + splitmix64(s ^ 0xabcdef) % (r - 2);
        jd[j] = ((ja[j] as u128 + (jb[j] as u128) * (n as u128)) % (r as u128)) as u64;
    }

    let mut ws = [Walker { s: 0, a: 0, b: 0, rng: 0, hist: [u64::MAX; 4], steps: 0 }; W];
    for i in 0..W {
        ws[i].rng = splitmix64(seed ^ (0x57414c4bu64.wrapping_add((i as u64).wrapping_mul(0x9e3779b97f4a7c15))));
        start_walker(&mut ws[i], r, n);
    }

    let sqrtr = (r as f64).sqrt();
    let walker_cap = sqrtr as u64;
    let global_cap = (job.cap_mult * sqrtr) as u64;

    let mut steps: u64 = 0;
    let mut dps: u64 = 0;
    let mut useless: u64 = 0;
    let mut lag2: u64 = 0;
    let mut lag3: u64 = 0;
    let mut lag4: u64 = 0;
    let mut lag_events: u64 = 0;
    let mut capped: u64 = 0;
    let mut found: u8 = 0;
    let mut k_ok: u8 = 0;

    while found == 0 && steps < global_cap {
        for i in 0..W {
            if found != 0 { break; }
            let w = &mut ws[i];
            if use_neg && w.s > r - w.s {
                w.s = r - w.s;
                w.a = if w.a != 0 { r - w.a } else { 0 };
                w.b = if w.b != 0 { r - w.b } else { 0 };
            }
            let rep = w.s;
            let mut cyc = false;
            if w.hist[1] == rep { lag2 += 1; cyc = true; }
            else if w.hist[2] == rep { lag3 += 1; cyc = true; }
            else if w.hist[3] == rep { lag4 += 1; cyc = true; }

            if (rep & dpmask) == 0 {
                dps += 1;
                if let Some((a2, b2)) = dp.probe_or_insert(rep, w.a, w.b) {
                    if a2 == w.a && b2 == w.b {
                        useless += 1;
                    } else {
                        let dbb = if w.b >= b2 { w.b - b2 } else { w.b + r - b2 };
                        if dbb == 0 {
                            useless += 1;
                        } else {
                            let da = if a2 >= w.a { a2 - w.a } else { a2 + r - w.a };
                            let inv = modinv(dbb, r);
                            let k = ((da as u128 * inv as u128) % (r as u128)) as u64;
                            found = 1;
                            k_ok = if k == n { 1 } else { 0 };
                            break;
                        }
                    }
                }
            }

            let mut idx = (splitmix64(rep ^ 0x9e3779b97f4a7c15) >> (64 - log_j)) as usize;
            if cyc {
                lag_events += 1;
                idx = match mode {
                    0 | 1 => (idx + 1) & j_mask,
                    2 => (idx + j_half) & j_mask,
                    3 => {
                        let h = splitmix64(rep ^ lag_events.wrapping_mul(0x9e3779b97f4a7c15));
                        let delta = 1 + (h % ((j_size - 1) as u64)) as usize;
                        (idx + delta) & j_mask
                    }
                    _ => unreachable!(),
                };
            }
            w.hist[3] = w.hist[2]; w.hist[2] = w.hist[1]; w.hist[1] = w.hist[0]; w.hist[0] = rep;
            w.a = addmod(w.a, ja[idx], r);
            w.b = addmod(w.b, jb[idx], r);
            w.s = addmod(w.s, jd[idx], r);
            w.steps += 1;
            steps += 1;
            if w.steps >= walker_cap {
                capped += 1;
                start_walker(w, r, n);
            }
        }
    }

    RunResult {
        idx: job.idx, ci: job.ci, ti: job.ti, j_size, db: job.db, mode,
        steps, dps, useless, lag2, lag3, lag4, capped,
        trapped: if found == 0 { 1 } else { 0 }, found, k_ok,
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let threads: usize = if args.len() > 1 { args[1].parse().unwrap_or(16) } else { 16 };

    // stdin: ci ti r n seed J db mode cap_mult
    let stdin = io::stdin();
    let mut jobs = Vec::new();
    for line in stdin.lock().lines() {
        let l = line.unwrap();
        let t = l.trim();
        if t.is_empty() { continue; }
        let p: Vec<&str> = t.split_whitespace().collect();
        jobs.push(Job {
            idx: jobs.len(),
            ci: p[0].parse().unwrap(),
            ti: p[1].parse().unwrap(),
            r: p[2].parse().unwrap(),
            n: p[3].parse().unwrap(),
            seed: p[4].parse().unwrap(),
            j_size: p[5].parse().unwrap(),
            db: p[6].parse().unwrap(),
            mode: p[7].parse().unwrap(),
            cap_mult: p[8].parse().unwrap(),
        });
    }

    let n_jobs = jobs.len();
    let jobs = Arc::new(jobs);
    let next_idx = Arc::new(Mutex::new(0usize));
    let results = Arc::new(Mutex::new(vec![RunResult::default(); n_jobs]));

    let mut handles = Vec::with_capacity(threads);
    for _ in 0..threads {
        let jobs = Arc::clone(&jobs);
        let next_idx = Arc::clone(&next_idx);
        let results = Arc::clone(&results);
        handles.push(thread::spawn(move || {
            let mut dp = DpTable::new(15);
            let mut local = Vec::with_capacity(128);
            loop {
                let (start, end) = {
                    let mut g = next_idx.lock().unwrap();
                    let s = *g;
                    if s >= jobs.len() { break; }
                    let e = (s + 64).min(jobs.len());
                    *g = e;
                    (s, e)
                };
                local.clear();
                for j in start..end { local.push(run_one(jobs[j], &mut dp)); }
                let mut rg = results.lock().unwrap();
                for r in &local { rg[r.idx] = *r; }
            }
        }));
    }
    for h in handles { h.join().unwrap(); }

    let rg = results.lock().unwrap();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for r in rg.iter() {
        writeln!(
            out,
            "{} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            r.ci, r.ti, r.j_size, r.db, r.mode, r.steps, r.dps, r.useless,
            r.lag2, r.lag3, r.lag4, r.capped, r.trapped, r.found, r.k_ok
        ).unwrap();
    }
    out.flush().unwrap();
}
