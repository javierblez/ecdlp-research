// T-2037 fresh no-peer-code Rust reimplementation of the scalar-class G6 walk
// used by S-02589/S-02599 and S-02589 long-run trajectories.
// Walk: mu6 orbits in Z_r canonicalised to minimum numeric representative;
// natural index = SplitMix64-style mix64(canonical) mod J; index+1 escape on a
// repeat at lag 2..12, history reset; jump offset added mod r then canonicalised.
// Runs each selected S-02599 row (59 mild tables + 59 matched clean controls)
// for 16,000,000 additions under start0 (S-02599 seed) and one fresh start salt.
// Also runs a passive sustained-3P period detector P=1..64 for exact-period
// features, collects 16 per-1M windows of lag-2 repeats and total escapes,
// inter-escape gap quantiles, and a short-gap cluster statistic (gap <= J).
use std::fmt::Write as FmtWrite;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

const M1: u64 = 0x9e3779b97f4a7c15;
const M2: u64 = 0xd1b54a32d192ed03;
const M3: u64 = 0x94d049bb133111eb;
const M4: u64 = 0xbf58476d1ce4e5b9;
const M5: u64 = 0xdb4f0b9175ae2165;
const M6: u64 = 0xa0761d6478bd642f;
const CA_CONST: u64 = 0x63615f73656564;
const CB_CONST: u64 = 0x63625f73656564;
const START0_CONST: u64 = 0x5354415254;
const SALT_CONST: u64 = 0x53414c545f323032;
const STEPS: u64 = 16_000_000;
const WIN: u64 = 1_000_000;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(M1);
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}

#[inline(always)]
fn mulm(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}

#[inline(always)]
fn canon(s: u64, r: u64, lam: u64, lam2: u64) -> u64 {
    let a = mulm(s, lam, r);
    let b = mulm(s, lam2, r);
    let mut m = if s != 0 {
        let rs = r - s;
        if s < rs { s } else { rs }
    } else {
        0
    };
    if a != 0 {
        let ra = r - a;
        let v = if a < ra { a } else { ra };
        if v < m { m = v; }
    }
    if b != 0 {
        let rb = r - b;
        let v = if b < rb { b } else { rb };
        if v < m { m = v; }
    }
    m
}

#[derive(Clone)]
struct Row {
    idx: usize,
    label: String,
    group: String,
    curve: u32,
    j: u32,
    table: u32,
    r: u64,
    lam: u64,
}

fn parse_input(path: &str) -> Vec<Row> {
    let f = File::open(path).expect("open input");
    let mut rows = Vec::new();
    for (ln, line) in BufReader::new(f).lines().enumerate() {
        let line = line.unwrap();
        if ln == 0 || line.trim().is_empty() { continue; }
        let f: Vec<&str> = line.split(',').collect();
        assert!(f.len() >= 8, "bad input line {}", ln + 1);
        rows.push(Row {
            idx: f[0].parse().unwrap(),
            label: f[1].to_string(),
            group: f[2].to_string(),
            curve: f[3].parse().unwrap(),
            j: f[4].parse().unwrap(),
            table: f[5].parse().unwrap(),
            r: f[6].parse().unwrap(),
            lam: f[7].parse().unwrap(),
        });
    }
    rows
}

struct RunOut {
    lag2_200k: u64,
    esc_200k: u64,
    lag2_4m: u64,
    esc_4m: u64,
    lag2_8m: u64,
    esc_8m: u64,
    lag2_16m: u64,
    esc_16m: u64,
    lag2_w: [u64; 16],
    esc_w: [u64; 16],
    g_min: u64,
    g_p10: u64,
    g_p25: u64,
    g_p50: u64,
    g_p75: u64,
    g_p90: u64,
    g_p95: u64,
    g_p99: u64,
    g_max: u64,
    g_mean: f64,
    g_cluster_max_j: u64,
    g_short_count: u64,
    detp_le12: u32,
    dets_le12: u64,
    detp_13_64: u32,
    dets_13_64: u64,
    detp_any: u32,
    dets_any: u64,
}

fn simulate(row: &Row, salt: bool) -> RunOut {
    let r = row.r;
    let lam = row.lam;
    let lam2 = mulm(lam, lam, r);
    let j = row.j as usize;
    let jmask = (j as u64) - 1;
    let base = 19562026u64
        ^ ((row.curve as u64 + 1).wrapping_mul(M1))
        ^ ((row.j as u64).wrapping_mul(M2))
        ^ ((row.table as u64 + 1).wrapping_mul(M3));
    let ca = mix64(base ^ CA_CONST);
    let cb = mix64(base.rotate_left(23) ^ CB_CONST);
    let mut offs = Vec::with_capacity(j);
    for jj in 0..j {
        let h1 = mix64(ca ^ ((jj as u64 + 1).wrapping_mul(M5)));
        let h2 = mix64(cb ^ ((jj as u64 + 1).wrapping_mul(M6)));
        let mut v = (h1 ^ h2) % r;
        if v == 0 { v = 1; }
        offs.push(v);
    }
    let start_const = if salt { SALT_CONST } else { START0_CONST };
    let s0raw = mix64(ca ^ cb.rotate_left(17) ^ start_const);
    let s = 1 + (s0raw % (r - 1));
    let mut state = canon(s, r, lam, lam2);
    assert!(state != 0, "zero start state");

    let mut hist = [0u64; 12];
    let mut hist_len = 0usize;
    let mut last_idx = 0usize;
    let mut recent = [0u64; 65];
    let mut rec_len = 0usize;
    let mut match_run = [0u32; 65];
    let mut detp_le12 = 0u32;
    let mut dets_le12 = 0u64;
    let mut detp_13_64 = 0u32;
    let mut dets_13_64 = 0u64;
    let mut detp_any = 0u32;
    let mut dets_any = 0u64;
    let mut lag2_w = [0u64; 16];
    let mut esc_w = [0u64; 16];
    let mut lag2_tot = 0u64;
    let mut esc_tot = 0u64;
    let mut lag2_200k = 0u64;
    let mut esc_200k = 0u64;
    let mut lag2_4m = 0u64;
    let mut esc_4m = 0u64;
    let mut lag2_8m = 0u64;
    let mut esc_8m = 0u64;
    let mut gaps: Vec<u64> = Vec::new();
    let mut last_escape = 0u64;

    for step in 1..=STEPS {
        let lim = if hist_len < 12 { hist_len } else { 12 };
        let mut found = 0usize;
        let mut l = 2usize;
        while l <= lim {
            if hist[l - 1] == state {
                found = l;
                break;
            }
            l += 1;
        }
        let idx: usize;
        if found != 0 {
            idx = ((last_idx + 1) & jmask as usize) as usize;
            esc_tot += 1;
            if found == 2 { lag2_tot += 1; }
            if last_escape != 0 {
                gaps.push(step - last_escape);
            }
            last_escape = step;
        } else {
            idx = (mix64(state) & jmask) as usize;
        }
        let mut sum = state + offs[idx];
        if sum >= r { sum -= r; }
        let next = canon(sum, r, lam, lam2);
        if found != 0 {
            hist_len = 1;
            hist[0] = state;
        } else {
            let nl = if hist_len < 12 { hist_len + 1 } else { 12 };
            let mut k = nl - 1;
            while k >= 1 {
                hist[k] = hist[k - 1];
                k -= 1;
            }
            hist[0] = state;
            hist_len = nl;
        }
        last_idx = idx;
        state = next;

        let win = ((step - 1) / WIN) as usize;
        if found != 0 {
            esc_w[win] += 1;
            if found == 2 { lag2_w[win] += 1; }
        }
        if step == 200_000 {
            lag2_200k = lag2_tot;
            esc_200k = esc_tot;
        }
        if step == 4_000_000 {
            lag2_4m = lag2_tot;
            esc_4m = esc_tot;
        }
        if step == 8_000_000 {
            lag2_8m = lag2_tot;
            esc_8m = esc_tot;
        }

        // Passive exact-period detector: canonical sequence sustained 3P.
        let shift = if rec_len < 64 { rec_len } else { 64 };
        let mut k = shift;
        while k >= 1 {
            recent[k] = recent[k - 1];
            k -= 1;
        }
        recent[0] = state;
        if rec_len < 65 { rec_len += 1; }
        let mut p = 1usize;
        while p <= 64 {
            if rec_len > p && recent[0] == recent[p] {
                match_run[p] += 1;
                let need = 3u32 * p as u32;
                if match_run[p] >= need {
                    if detp_any == 0 {
                        detp_any = p as u32;
                        dets_any = step;
                    }
                    if p <= 12 && detp_le12 == 0 {
                        detp_le12 = p as u32;
                        dets_le12 = step;
                    }
                    if p >= 13 && detp_13_64 == 0 {
                        detp_13_64 = p as u32;
                        dets_13_64 = step;
                    }
                }
            } else {
                match_run[p] = 0;
            }
            p += 1;
        }
    }

    let lag2_16m = lag2_tot;
    let esc_16m = esc_tot;
    // Gap statistics and short-gap (gap <= J) maximal consecutive cluster.
    let mut cluster_max = 0u64;
    let mut short_count = 0u64;
    let mut cur = 0u64;
    let tau = row.j as u64;
    for &g in &gaps {
        if g <= tau {
            cur += 1;
            short_count += 1;
            if cur > cluster_max { cluster_max = cur; }
        } else {
            cur = 0;
        }
    }
    gaps.sort_unstable();
    let n = gaps.len();
    let pct = |num: usize, den: usize| -> u64 {
        if n == 0 { 0 } else {
            let idx = ((n * num + den - 1) / den).saturating_sub(1).min(n - 1);
            gaps[idx]
        }
    };
    let (g_min, g_p10, g_p25, g_p50, g_p75, g_p90, g_p95, g_p99, g_max) = if n == 0 {
        (0, 0, 0, 0, 0, 0, 0, 0, 0)
    } else {
        (gaps[0], pct(10, 100), pct(25, 100), pct(50, 100), pct(75, 100),
         pct(90, 100), pct(95, 100), pct(99, 100), gaps[n - 1])
    };
    let g_mean = if n == 0 { 0.0 } else {
        gaps.iter().map(|&x| x as f64).sum::<f64>() / n as f64
    };
    RunOut {
        lag2_200k, esc_200k, lag2_4m, esc_4m, lag2_8m, esc_8m, lag2_16m, esc_16m,
        lag2_w, esc_w, g_min, g_p10, g_p25, g_p50, g_p75, g_p90, g_p95, g_p99, g_max,
        g_mean, g_cluster_max_j: cluster_max, g_short_count: short_count,
        detp_le12, dets_le12, detp_13_64, dets_13_64, detp_any, dets_any,
    }
}

const HEADER: &str = "idx,seed,label,group,curve,J,table,r,lam,lag2_200k,esc_200k,lag2_4m,esc_4m,lag2_8m,esc_8m,lag2_16m,esc_16m,a_eff_4m,a_eff_8m,a_eff_16m,lag2_w0,lag2_w1,lag2_w2,lag2_w3,lag2_w4,lag2_w5,lag2_w6,lag2_w7,lag2_w8,lag2_w9,lag2_w10,lag2_w11,lag2_w12,lag2_w13,lag2_w14,lag2_w15,esc_w0,esc_w1,esc_w2,esc_w3,esc_w4,esc_w5,esc_w6,esc_w7,esc_w8,esc_w9,esc_w10,esc_w11,esc_w12,esc_w13,esc_w14,esc_w15,g_min,g_p10,g_p25,g_p50,g_p75,g_p90,g_p95,g_p99,g_max,g_mean,g_cluster_max_J,g_short_count,detP_le12,detS_le12,detP_13_64,detS_13_64,detP_any,detS_any";

fn format_row(row: &Row, seed: u8, o: &RunOut) -> String {
    let j = row.j as f64;
    let a4 = 4_000_000.0 / (j * o.lag2_4m as f64);
    let a8 = 8_000_000.0 / (j * o.lag2_8m as f64);
    let a16 = 16_000_000.0 / (j * o.lag2_16m as f64);
    let mut s = String::with_capacity(700);
    write!(
        s,
        "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.6},{:.6},{:.6}",
        row.idx, seed, row.label, row.group, row.curve, row.j, row.table, row.r, row.lam,
        o.lag2_200k, o.esc_200k, o.lag2_4m, o.esc_4m, o.lag2_8m, o.esc_8m, o.lag2_16m, o.esc_16m,
        a4, a8, a16
    ).unwrap();
    for w in 0..16 { write!(s, ",{}", o.lag2_w[w]).unwrap(); }
    for w in 0..16 { write!(s, ",{}", o.esc_w[w]).unwrap(); }
    write!(
        s,
        ",{},{},{},{},{},{},{},{},{},{:.4},{},{},{},{},{},{},{},{}",
        o.g_min, o.g_p10, o.g_p25, o.g_p50, o.g_p75, o.g_p90, o.g_p95, o.g_p99, o.g_max, o.g_mean,
        o.g_cluster_max_j, o.g_short_count,
        o.detp_le12, o.dets_le12, o.detp_13_64, o.dets_13_64, o.detp_any, o.dets_any
    ).unwrap();
    s
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let infile = args.get(1).map(|s| s.as_str()).unwrap_or("inputs2037.tsv");
    let outfile = args.get(2).map(|s| s.as_str()).unwrap_or("rows2037.csv");
    let nthreads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);
    let rows = Arc::new(parse_input(infile));
    let njobs = rows.len() * 2;
    let jobs: Arc<Vec<(usize, u8)>> = Arc::new((0..rows.len()).flat_map(|i| vec![(i, 0u8), (i, 1u8)]).collect());
    let next = Arc::new(AtomicUsize::new(0));
    let slots: Vec<std::sync::Mutex<Option<String>>> = (0..njobs).map(|_| std::sync::Mutex::new(None)).collect();
    let t0 = std::time::Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..nthreads {
            let rows = Arc::clone(&rows);
            let jobs = Arc::clone(&jobs);
            let next = Arc::clone(&next);
            let slots = &slots;
            scope.spawn(move || loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                if k >= njobs { break; }
                let (ri, seed) = jobs[k];
                let out = simulate(&rows[ri], seed == 1);
                let line = format_row(&rows[ri], seed, &out);
                *slots[k].lock().unwrap() = Some(line);
            });
        }
    });
    let mut f = File::create(outfile).expect("create output");
    writeln!(f, "{}", HEADER).unwrap();
    for slot in slots {
        let line = slot.into_inner().unwrap().expect("missing result");
        writeln!(f, "{}", line).unwrap();
    }
    eprintln!("done jobs={} threads={} elapsed_s={:.2}", njobs, nthreads, t0.elapsed().as_secs_f64());
}
