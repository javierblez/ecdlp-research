// Fresh, self-contained stdlib Rust scalar-class G6 walk engine for T-2272.
// Model: mu6 canonical min-representative walk on Z/rZ, SplitMix64 index & jump offsets,
// lag 2..12 repeat detection with (last_idx + 1) mod J escape and history reset,
// per-1M window lag2 counters (w0..w15), and passive sustained-3P period detector (P=1..64).
// Zero external crates; standard library only.

use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

const K1: u64 = 0x9e3779b97f4a7c15;
const K2: u64 = 0xd1b54a32d192ed03;
const K3: u64 = 0x94d049bb133111eb;
const K4: u64 = 0xbf58476d1ce4e5b9;
const K5: u64 = 0xdb4f0b9175ae2165;
const K6: u64 = 0xa0761d6478bd642f;
const TAG_A: u64 = 0x63615f73656564;
const TAG_B: u64 = 0x63625f73656564;

#[inline(always)]
fn sm64(mut z: u64) -> u64 {
    z = z.wrapping_add(K1);
    z = (z ^ (z >> 30)).wrapping_mul(K4);
    z = (z ^ (z >> 27)).wrapping_mul(K3);
    z ^ (z >> 31)
}

#[inline(always)]
fn fold_neg(v: u64, r: u64) -> u64 {
    let nv = r - v;
    if v <= nv { v } else { nv }
}

#[inline(always)]
fn mul_mod_hw(s: u64, lam: u64, r: u64, lam_over_r: f64) -> u64 {
    // Exact for s, lam, r < 2^45 (well within f64 53-bit significand)
    let q = ((s as f64) * lam_over_r) as u64;
    let rem = (s.wrapping_mul(lam)).wrapping_sub(q.wrapping_mul(r)) as i64;
    let mut u = if rem < 0 { rem + (r as i64) } else { rem } as u64;
    if u >= r {
        u -= r;
    }
    u
}

#[inline(always)]
fn fold_mu6(s: u64, r: u64, lam: u64, lam_sign: i32, lam_over_r: f64) -> u64 {
    if s == 0 {
        return 0;
    }
    let a = mul_mod_hw(s, lam, r, lam_over_r);
    let b = if lam_sign > 0 {
        let mut t = a + s;
        if t >= r { t -= r; }
        t
    } else if a >= s {
        a - s
    } else {
        a + r - s
    };
    let x = fold_neg(s, r);
    let y = fold_neg(a, r);
    let z = fold_neg(b, r);
    let m = if x < y { x } else { y };
    if m < z { m } else { z }
}

#[derive(Clone)]
struct Job {
    id: usize,
    curve: u32,
    j: u32,
    table: u32,
    r: u64,
    lam: u64,
    salt: u64,
}

#[derive(Clone, Default)]
struct OutRow {
    id: usize,
    l200k: u64,
    e200k: u64,
    l4m: u64,
    e4m: u64,
    l8m: u64,
    e8m: u64,
    l16m: u64,
    e16m: u64,
    det_p: u32,
    det_s: u64,
    w: [u32; 16],
}

fn run_one(jb: &Job, max_steps: u64, track_det: bool) -> OutRow {
    let r = jb.r;
    let lam = jb.lam;
    let lam_over_r = (lam as f64) / (r as f64);
    let lam2 = (((lam as u128) * (lam as u128)) % (r as u128)) as u64;
    let lam_sign: i32 = if (lam2 + lam + 1) % r == 0 {
        1
    } else if (lam2 + r - lam + 1) % r == 0 {
        -1
    } else {
        panic!("Unexpected lambda relation for r={}", r);
    };

    let j = jb.j as usize;
    let jmask = (jb.j - 1) as u64;

    let base = 19562026u64
        ^ ((jb.curve as u64 + 1).wrapping_mul(K1))
        ^ ((jb.j as u64).wrapping_mul(K2))
        ^ ((jb.table as u64 + 1).wrapping_mul(K3));
    let ca = sm64(base ^ TAG_A);
    let cb = sm64(base.rotate_left(23) ^ TAG_B);

    let mut offs = [0u64; 1024];
    for t in 0..j {
        let hu = sm64(ca ^ ((t as u64 + 1).wrapping_mul(K5)));
        let hv = sm64(cb ^ ((t as u64 + 1).wrapping_mul(K6)));
        let mut v = (hu ^ hv) % r;
        if v == 0 { v = 1; }
        offs[t] = v;
    }

    let raw0 = sm64(ca ^ cb.rotate_left(17) ^ jb.salt);
    let s0 = 1u64 + (raw0 % (r - 1));
    let mut state = fold_mu6(s0, r, lam, lam_sign, lam_over_r);

    let mut ring = [0u64; 16];
    let mut head: usize = 0;
    let mut hlen: usize = 0;
    let mut last_idx: u32 = 0;
    let mut lag2: u64 = 0;
    let mut esc: u64 = 0;

    // Sustained-3P passive period detector (P=1..=64)
    // Track circular state buffer of last 64 states (buf[step & 63]) and per-P match run lengths.
    // Once triggered, det_p/det_s are locked at the first trigger (smallest P on ties).
    let mut pbuf = [0u64; 64];
    pbuf[0] = state;
    let mut prun = [0u16; 65];
    let mut det_p: u32 = 0;
    let mut det_s: u64 = 0;

    let mut out = OutRow { id: jb.id, ..Default::default() };
    let mut prev_w_lag2: u64 = 0;

    for step in 1..=max_steps {
        let mut hit: usize = 0;
        for l in 2..=hlen {
            if ring[(head.wrapping_sub(l - 1)) & 15] == state {
                hit = l;
                break;
            }
        }
        let idx: u32;
        if hit != 0 {
            let mut nx = last_idx + 1;
            if nx == jb.j { nx = 0; }
            idx = nx;
            esc += 1;
            if hit == 2 { lag2 += 1; }
            head = 0;
            ring[0] = state;
            hlen = 1;
        } else {
            idx = (sm64(state) & jmask) as u32;
            head = (head + 1) & 15;
            ring[head] = state;
            if hlen < 12 { hlen += 1; }
        }
        last_idx = idx;

        let mut nxt = state + offs[idx as usize];
        if nxt >= r { nxt -= r; }
        state = fold_mu6(nxt, r, lam, lam_sign, lam_over_r);

        if track_det && det_p == 0 {
            let slot = (step as usize) & 63;
            let pmax = if step < 64 { step as usize } else { 64 };
            for p in 1..=pmax {
                let prev = pbuf[(step as usize - p) & 63];
                if state == prev {
                    prun[p] += 1;
                    if (prun[p] as usize) >= 3 * p {
                        det_p = p as u32;
                        det_s = step;
                        break;
                    }
                } else {
                    prun[p] = 0;
                }
            }
            pbuf[slot] = state;
        }

        if step == 200_000 {
            out.l200k = lag2;
            out.e200k = esc;
        }
        if step % 1_000_000 == 0 {
            let wi = (step / 1_000_000 - 1) as usize;
            if wi < 16 {
                out.w[wi] = (lag2 - prev_w_lag2) as u32;
                prev_w_lag2 = lag2;
            }
            if step == 4_000_000 {
                out.l4m = lag2;
                out.e4m = esc;
            } else if step == 8_000_000 {
                out.l8m = lag2;
                out.e8m = esc;
            } else if step == 16_000_000 {
                out.l16m = lag2;
                out.e16m = esc;
            }
        }
    }

    out.det_p = det_p;
    out.det_s = det_s;
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: {} <jobs.tsv> <out.tsv> [nthreads=16] [max_steps=16000000] [track_det=1]", args[0]);
        std::process::exit(1);
    }
    let in_path = &args[1];
    let out_path = &args[2];
    let nthreads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
    let max_steps: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(16_000_000);
    let track_det: bool = args.get(5).and_then(|s| s.parse::<u32>().ok()).unwrap_or(1) != 0;

    let f = File::open(in_path).expect("open input jobs");
    let mut jobs = Vec::new();
    for line in BufReader::new(f).lines() {
        let l = line.expect("read line");
        let t = l.trim();
        if t.is_empty() || t.starts_with('#') { continue; }
        let p: Vec<&str> = t.split_whitespace().collect();
        jobs.push(Job {
            id: p[0].parse().unwrap(),
            curve: p[1].parse().unwrap(),
            j: p[2].parse().unwrap(),
            table: p[3].parse().unwrap(),
            r: p[4].parse().unwrap(),
            lam: p[5].parse().unwrap(),
            salt: u64::from_str_radix(p[6].trim_start_matches("0x"), 16).unwrap(),
        });
    }

    let n = jobs.len();
    let jobs_arc = Arc::new(jobs);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::new();

    for _ in 0..nthreads.min(n.max(1)) {
        let jb = Arc::clone(&jobs_arc);
        let nx = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut local = Vec::new();
            loop {
                let i = nx.fetch_add(1, Ordering::Relaxed);
                if i >= jb.len() { break; }
                local.push((i, run_one(&jb[i], max_steps, track_det)));
            }
            local
        }));
    }

    let mut results = vec![OutRow::default(); n];
    for h in handles {
        for (i, row) in h.join().unwrap() {
            results[i] = row;
        }
    }

    let mut w = BufWriter::new(File::create(out_path).expect("create output"));
    for r in &results {
        write!(
            w,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.id, r.l200k, r.e200k, r.l4m, r.e4m, r.l8m, r.e8m, r.l16m, r.e16m, r.det_p, r.det_s
        ).unwrap();
        for wi in 0..16 {
            write!(w, "\t{}", r.w[wi]).unwrap();
        }
        writeln!(w).unwrap();
    }
    w.flush().unwrap();
}
