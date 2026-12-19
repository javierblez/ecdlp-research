// T-2176: scalar-class G6 walk engine (mod-J index for non-power-of-two J; 3P detector) with passive sustained-3P period detector P=1..64 (derived from w09 T-2090 engine) written from the declared model
// specification (no peer source copied or executed).  Stdlib only.
//
// Model (scalar-class G6, as declared in T-2037/T-2067/T-2090):
//   r prime, lam primitive 6th root of 1 mod r.  State in Z_r is folded to the
//   minimum representative of the mu6 orbit {+-s, +-lam*s, +-lam^2*s}.
//   History holds the last <=12 canonical states (most recent first).
//   Each addition looks for the smallest lag l in 2..=12 with history[l-1]==s;
//   a hit is an escape, uses jump index (last_idx+1) mod J and resets the
//   history to [s]; otherwise index = mix64(s) mod J.  The jump offset
//   offs[idx] mod r is added, the sum is folded again.  Jump offsets and the
//   start state are derived from (curve, J, table) by SplitMix64 mixing;
//   only the 64-bit start constant and the two source tags are fixed here.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

const G1: u64 = 0x9e37_79b9_7f4a_7c15;
const G2: u64 = 0xd1b5_4a32_d192_ed03;
const G3: u64 = 0x94d0_49bb_1331_11eb;
const G4: u64 = 0xbf58_476d_1ce4_e5b9;
const G5: u64 = 0xdb4f_0b91_75ae_2165;
const G6: u64 = 0xa076_1d64_78bd_642f;
const TAG_A: u64 = 0x6361_5f73_6565_64;
const TAG_B: u64 = 0x6362_5f73_6565_64;
const STEPS: u64 = 16_000_000;
const NTHREAD_DEFAULT: usize = 16;

#[inline(always)]
fn sm64(mut z: u64) -> u64 {
    z = z.wrapping_add(G1);
    z = (z ^ (z >> 30)).wrapping_mul(G4);
    z = (z ^ (z >> 27)).wrapping_mul(G3);
    z ^ (z >> 31)
}

// Fast reduction of a < r^2 (< 2^88) modulo r (< 2^44) using an f64 quotient
// estimate corrected by at most a couple of additions/subtractions.
#[inline(always)]
fn red(p: u128, r: u64, inv_r: f64) -> u64 {
    let q = ((p as f64) * inv_r) as u128;
    let rr = r as u128;
    // q is within +-1 of floor(p/r); do a signed-safe correction in u128.
    if q * rr <= p {
        let mut rem = p - q * rr;
        while rem >= rr {
            rem -= rr;
        }
        rem as u64
    } else {
        let mut rem = q * rr - p;
        while rem >= rr {
            rem -= rr;
        }
        // p - q*r = -rem  => (r - rem) mod r
        if rem == 0 { 0 } else { r - (rem as u64) }
    }
}

#[inline(always)]
fn fold_neg(v: u64, r: u64) -> u64 {
    if v == 0 { 0 } else if v <= r - v { v } else { r - v }
}

#[inline(always)]
fn fold(s: u64, r: u64, lam: u64, lam2: u64, inv_r: f64) -> u64 {
    let a = red((s as u128) * (lam as u128), r, inv_r);
    let b = red((s as u128) * (lam2 as u128), r, inv_r);
    let x = fold_neg(s, r);
    let y = fold_neg(a, r);
    let z = fold_neg(b, r);
    x.min(y).min(z)
}

#[inline(always)]
fn mul_mod(a: u64, b: u64, r: u64, inv_r: f64) -> u64 {
    red((a as u128) * (b as u128), r, inv_r)
}

struct Spec {
    idx: usize,
    curve: u32,
    j: usize,
    table: u32,
    r: u64,
    lam: u64,
}

fn load_specs(path: &str) -> Vec<Spec> {
    let f = File::open(path).expect("open specs");
    let mut v = Vec::new();
    for (n, line) in BufReader::new(f).lines().enumerate() {
        let line = line.expect("read");
        if n == 0 || line.trim().is_empty() { continue; }
        let c: Vec<&str> = line.split(',').collect();
        assert!(c.len() >= 6, "bad spec line {}", n + 1);
        v.push(Spec {
            idx: c[0].parse().unwrap(),
            curve: c[1].parse().unwrap(),
            j: c[2].parse().unwrap(),
            table: c[3].parse().unwrap(),
            r: c[4].parse().unwrap(),
            lam: c[5].parse().unwrap(),
        });
    }
    v
}

// Cumulative lag-2 and escape counts at the checkpoints 200k, 1M, 2M ... 16M.
struct Counts {
    lag2: [u64; 17], // [0]=200k, [1..=16]=1M..16M
    esc: [u64; 17],
    detp: u32,
    dets: u64,
}

fn walk(sp: &Spec, start_const: u64) -> Counts {
    let r = sp.r;
    let inv_r = 1.0f64 / (r as f64);
    let lam = sp.lam;
    let lam2 = mul_mod(lam, lam, r, inv_r);
    let j = sp.j;
    assert!(j >= 2);

    let base = 19_562_026u64
        ^ (sp.curve as u64 + 1).wrapping_mul(G1)
        ^ (sp.j as u64).wrapping_mul(G2)
        ^ (sp.table as u64 + 1).wrapping_mul(G3);
    let ca = sm64(base ^ TAG_A);
    let cb = sm64(base.rotate_left(23) ^ TAG_B);

    let mut offs = vec![0u64; j];
    for t in 0..j {
        let hu = sm64(ca ^ ((t as u64 + 1).wrapping_mul(G5)));
        let hv = sm64(cb ^ ((t as u64 + 1).wrapping_mul(G6)));
        let mut v = ((hu ^ hv) as u128 % r as u128) as u64;
        if v == 0 { v = 1; }
        offs[t] = v;
    }
    let raw0 = sm64(ca ^ cb.rotate_left(17) ^ start_const);
    let s0 = 1 + raw0 % (r - 1);
    let mut state = fold(s0, r, lam, lam2, inv_r);

    let mut hist = [0u64; 12];
    let mut hlen = 0usize;
    let mut last_idx = 0usize;
    let mut lag2 = 0u64;
    let mut esc = 0u64;
    let mut out = Counts { lag2: [0; 17], esc: [0; 17], detp: 0, dets: 0 };
    let mut next_mark: u64 = 200_000;
    let mut mi = 0usize;
    let mut recent = [0u64; 65];
    let mut rec_len = 0usize;
    let mut match_run = [0u32; 65];

    for step in 1..=STEPS {
        let lim = if hlen < 12 { hlen } else { 12 };
        let mut hit = 0usize;
        if lim >= 2 {
            let mut l = 2usize;
            while l <= lim {
                if hist[l - 1] == state { hit = l; break; }
                l += 1;
            }
        }
        let idx: usize;
        if hit != 0 {
            idx = (((last_idx + 1) as u64) % (j as u64)) as usize;
            esc += 1;
            if hit == 2 { lag2 += 1; }
            hist[0] = state;
            hlen = 1;
        } else {
            idx = (sm64(state) % (j as u64)) as usize;
            let newlen = if hlen < 12 { hlen + 1 } else { 12 };
            let mut k = newlen - 1;
            while k >= 1 { hist[k] = hist[k - 1]; k -= 1; }
            hist[0] = state;
            hlen = newlen;
        }
        let mut sum = state + offs[idx];
        if sum >= r { sum -= r; }
        state = fold(sum, r, lam, lam2, inv_r);
        last_idx = idx;
        if step == next_mark {
            out.lag2[mi] = lag2;
            out.esc[mi] = esc;
            mi += 1;
            next_mark = if next_mark == 200_000 { 1_000_000 } else { next_mark + 1_000_000 };
        }
        {
            let mut k = if rec_len < 64 { rec_len } else { 64 };
            while k >= 1 { recent[k] = recent[k - 1]; k -= 1; }
            recent[0] = state;
            if rec_len < 65 { rec_len += 1; }
            let mut p = 1usize;
            while p <= 64 && p < rec_len {
                if recent[p] == state {
                    match_run[p] += 1;
                    if match_run[p] >= 3 * p as u32 && out.detp == 0 {
                        out.detp = p as u32;
                        out.dets = step;
                    }
                } else {
                    match_run[p] = 0;
                }
                p += 1;
            }
        }
    }
    out
}

fn main() {
    let a: Vec<String> = env::args().collect();
    // usage: g6_fresh input.csv salts.txt out.csv threads
    let infile = a.get(1).cloned().unwrap_or_else(|| "specs.csv".into());
    let saltfile = a.get(2).cloned().unwrap_or_else(|| "salts.txt".into());
    let outfile = a.get(3).cloned().unwrap_or_else(|| "rows.csv".into());
    let threads: usize = a.get(4).and_then(|s| s.parse().ok()).unwrap_or(NTHREAD_DEFAULT);
    let specs = Arc::new(load_specs(&infile));
    let mut salts: Vec<(String, u64)> = Vec::new();
    for line in BufReader::new(File::open(&saltfile).expect("salts")).lines() {
        let line = line.unwrap();
        let line = line.trim();
        if line.is_empty() { continue; }
        let mut it = line.split(',');
        let name = it.next().unwrap().to_string();
        let val = u64::from_str_radix(it.next().unwrap().trim_start_matches("0x"), 16).unwrap();
        salts.push((name, val));
    }
    let n = specs.len() * salts.len();
    let cursor = Arc::new(AtomicUsize::new(0));
    let slots: Vec<std::sync::Mutex<Option<String>>> =
        (0..n).map(|_| std::sync::Mutex::new(None)).collect();
    let t0 = std::time::Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let specs = Arc::clone(&specs);
            let cursor = Arc::clone(&cursor);
            let salts = &salts;
            let slots = &slots;
            scope.spawn(move || loop {
                let k = cursor.fetch_add(1, Ordering::Relaxed);
                if k >= n { break; }
                let si = k / salts.len();
                let ki = k % salts.len();
                let c = walk(&specs[si], salts[ki].1);
                let mut s = String::with_capacity(256);
                s.push_str(&format!("{},{},{}", specs[si].idx, salts[ki].0, specs[si].j));
                for x in c.lag2.iter() { s.push_str(&format!(",{}", x)); }
                for x in c.esc.iter() { s.push_str(&format!(",{}", x)); }
                s.push_str(&format!(",{},{}", c.detp, c.dets));
                *slots[k].lock().unwrap() = Some(s);
            });
        }
    });
    let mut w = BufWriter::new(File::create(&outfile).expect("create out"));
    write!(w, "idx,salt,J").unwrap();
    for t in 0..17 {
        let lab = if t == 0 { "200k".to_string() } else { format!("{}m", t) };
        write!(w, ",lag2_{}", lab).unwrap();
    }
    for t in 0..17 {
        let lab = if t == 0 { "200k".to_string() } else { format!("{}m", t) };
        write!(w, ",esc_{}", lab).unwrap();
    }
    write!(w, ",detp,dets").unwrap();
    writeln!(w).unwrap();
    for slot in slots {
        let line = slot.into_inner().unwrap().expect("slot");
        writeln!(w, "{}", line).unwrap();
    }
    eprintln!("done rows={} salts={} runs={} threads={} elapsed_s={:.3}",
        specs.len(), salts.len(), n, threads, t0.elapsed().as_secs_f64());
}
