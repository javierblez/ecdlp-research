// T-2047: fresh, self-contained scalar-class G6 walk engine for the expanded
// 236-row (118 S-02599 rows + 118 pre-registered fresh table ids) held-out
// salt replication.  No external crates; no peer code executed or copied.
//
// Model (scalar-class G6, same declared model as S-02589/S-02599/S-02609):
//   r = prime order (44-bit curves), lambda a primitive 6th root of 1 mod r.
//   State s in Z_r is canonicalised over the mu6 orbit
//   {+-s, +-lambda*s, +-lambda^2*s} to its minimum numeric representative.
//   At each addition: with history h[0]=s_{t-1},...,h[11]=s_{t-12}, a repeat
//   at the smallest lag l in 2..12 (h[l-1]==s_t) forces an escape jump index
//   (last_idx+1) mod J and resets history to [s_t]; otherwise index =
//   mix64(s_t) mod J.  A jump offset offs[idx] mod r is added and the result
//   is canonicalised again.
//   Seeds: base = 19562026 ^ ((curve+1)*M1) ^ (J*M2) ^ ((table+1)*M3),
//   ca=mix64(base^CA), cb=mix64(rotl(base,23)^CB), offsets from
//   mix64(ca^((j+1)*M5)) ^ mix64(cb^((j+1)*M6)), and start raw state from
//   ca ^ rotl(cb,17) ^ START_CONST.  Only START_CONST changes across seeds.
use std::env;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

const M1: u64 = 0x9e37_79b9_7f4a_7c15;
const M2: u64 = 0xd1b5_4a32_d192_ed03;
const M3: u64 = 0x94d0_49bb_1331_11eb;
const M4: u64 = 0xbf58_476d_1ce4_e5b9;
const M5: u64 = 0xdb4f_0b91_75ae_2165;
const M6: u64 = 0xa076_1d64_78bd_642f;
const CA_TAG: u64 = 0x6361_5f73_6565_64;
const CB_TAG: u64 = 0x6362_5f73_6565_64;
// Seed 0 reuses the declared start0 constant; seeds 1 and 2 are two new
// independent 64-bit fresh start constants (distinct from S-02609's SALT_202).
const START_CONST: [u64; 3] = [
    0x0000_0053_5441_5254,
    0x5341_4c54_5f32_3033,
    0x5341_4c54_5f32_3034,
];
const TOTAL_STEPS: u64 = 16_000_000;
const WINDOW: u64 = 1_000_000;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(M1);
    z = (z ^ (z >> 30)).wrapping_mul(M4);
    z = (z ^ (z >> 27)).wrapping_mul(M3);
    z ^ (z >> 31)
}

#[inline(always)]
fn mulmod(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}

#[inline(always)]
fn min_neg(v: u64, r: u64) -> u64 {
    if v == 0 { 0 } else { v.min(r - v) }
}

#[inline(always)]
fn canon(s: u64, r: u64, lam: u64, lam2: u64) -> u64 {
    let a = mulmod(s, lam, r);
    let b = mulmod(s, lam2, r);
    min_neg(s % r, r).min(min_neg(a, r)).min(min_neg(b, r))
}

#[derive(Clone)]
struct InputRow {
    idx: usize,
    curve: u32,
    j: u32,
    table: u32,
    r: u64,
    lam: u64,
}

fn read_inputs(path: &str) -> Vec<InputRow> {
    let f = File::open(path).expect("open inputs");
    let mut out = Vec::new();
    for (ln, line) in BufReader::new(f).lines().enumerate() {
        let line = line.expect("read line");
        if ln == 0 || line.trim().is_empty() { continue; }
        let f: Vec<&str> = line.split(',').collect();
        assert!(f.len() >= 10, "bad input row {}", ln + 1);
        out.push(InputRow {
            idx: f[0].parse().expect("idx"),
            curve: f[5].parse().expect("curve"),
            j: f[6].parse().expect("J"),
            table: f[7].parse().expect("table"),
            r: f[8].parse().expect("r"),
            lam: f[9].parse().expect("lam"),
        });
    }
    out
}

struct WalkResult {
    lag2_200k: u64,
    esc_200k: u64,
    lag2_w: [u64; 16],
    esc_w: [u64; 16],
    g_quant: [u64; 9], // min,p10,p25,p50,p75,p90,p95,p99,max
    g_cluster: u64,
    detp_le12: u32,
    dets_le12: u64,
    detp_13_64: u32,
    dets_13_64: u64,
    detp_any: u32,
    dets_any: u64,
}

fn run_walk(row: &InputRow, seed: usize) -> WalkResult {
    let r = row.r;
    let lam = row.lam;
    let lam2 = mulmod(lam, lam, r);
    let j = row.j as usize;
    assert!(j.is_power_of_two() && j >= 2, "J must be power of two");
    let base = 19_562_026u64
        ^ ((row.curve as u64 + 1).wrapping_mul(M1))
        ^ ((row.j as u64).wrapping_mul(M2))
        ^ ((row.table as u64 + 1).wrapping_mul(M3));
    let ca = mix64(base ^ CA_TAG);
    let cb = mix64(base.rotate_left(23) ^ CB_TAG);
    let mut offs = vec![0u64; j];
    for t in 0..j {
        let hu = mix64(ca ^ ((t as u64 + 1).wrapping_mul(M5)));
        let hv = mix64(cb ^ ((t as u64 + 1).wrapping_mul(M6)));
        let mut v = (hu ^ hv) % r;
        if v == 0 { v = 1; }
        offs[t] = v;
    }
    let start_raw = mix64(ca ^ cb.rotate_left(17) ^ START_CONST[seed]);
    let s_start = 1 + (start_raw % (r - 1));
    let mut state = canon(s_start, r, lam, lam2);
    assert!(state != 0, "zero start state");

    let mut hist = [0u64; 12];
    let mut hist_len = 0usize;
    let mut last_idx = 0usize;
    let mut lag2_tot = 0u64;
    let mut esc_tot = 0u64;
    let mut lag2_w = [0u64; 16];
    let mut esc_w = [0u64; 16];
    let mut lag2_200k = 0u64;
    let mut esc_200k = 0u64;
    let mut gaps: Vec<u64> = Vec::new();
    let mut last_escape = 0u64;

    // Passive exact-period detector: first sustained 3P consecutive matches
    // of s_t == s_{t-P}, for P in 1..64.
    let mut recent = [0u64; 65];
    let mut rec_len = 0usize;
    let mut match_run = [0u32; 65];
    let mut detp_le12 = 0u32;
    let mut dets_le12 = 0u64;
    let mut detp_13_64 = 0u32;
    let mut dets_13_64 = 0u64;
    let mut detp_any = 0u32;
    let mut dets_any = 0u64;

    for step in 1..=TOTAL_STEPS {
        // Repeat search at lags 2..12 against the history of prior states.
        let lim = if hist_len < 12 { hist_len } else { 12 };
        let mut found = 0usize;
        if lim >= 2 {
            let mut l = 2usize;
            loop {
                if hist[l - 1] == state { found = l; break; }
                l += 1;
                if l > lim { break; }
            }
        }
        let idx;
        if found != 0 {
            idx = (last_idx + 1) & (j - 1);
            esc_tot += 1;
            if found == 2 { lag2_tot += 1; }
            if last_escape != 0 { gaps.push(step - last_escape); }
            last_escape = step;
        } else {
            idx = (mix64(state) & (j as u64 - 1)) as usize;
        }
        let mut sum = state + offs[idx];
        if sum >= r { sum -= r; }
        let next = canon(sum, r, lam, lam2);

        // History update: reset to the escape source state on a repeat,
        // otherwise push the current state.
        if found != 0 {
            hist[0] = state;
            hist_len = 1;
        } else {
            let newlen = if hist_len < 12 { hist_len + 1 } else { 12 };
            let mut k = newlen - 1;
            while k >= 1 {
                hist[k] = hist[k - 1];
                k -= 1;
            }
            hist[0] = state;
            hist_len = newlen;
        }
        last_idx = idx;
        state = next;

        let win = ((step - 1) / WINDOW) as usize;
        if found != 0 {
            esc_w[win] += 1;
            if found == 2 { lag2_w[win] += 1; }
        }
        if step == 200_000 {
            lag2_200k = lag2_tot;
            esc_200k = esc_tot;
        }

        {
            let mut k = if rec_len < 64 { rec_len } else { 64 };
            while k >= 1 {
                recent[k] = recent[k - 1];
                k -= 1;
            }
            recent[0] = state;
            if rec_len < 65 { rec_len += 1; }
            let mut p = 1usize;
            while p <= 64 && p < rec_len {
                if recent[p] == state {
                    match_run[p] += 1;
                    if match_run[p] >= 3 * p as u32 {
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
    }

    // Gap statistics: maximal run of consecutive short gaps (<= J).
    let tau = row.j as u64;
    let mut cluster = 0u64;
    let mut cur = 0u64;
    for &g in &gaps {
        if g <= tau {
            cur += 1;
            if cur > cluster { cluster = cur; }
        } else {
            cur = 0;
        }
    }
    gaps.sort_unstable();
    let n = gaps.len();
    let q = |num: usize, den: usize| -> u64 {
        if n == 0 { return 0; }
        let pos = (n * num + den - 1) / den;
        gaps[(pos.saturating_sub(1)).min(n - 1)]
    };
    let g_quant = if n == 0 {
        [0u64; 9]
    } else {
        [gaps[0], q(10, 100), q(25, 100), q(50, 100), q(75, 100),
         q(90, 100), q(95, 100), q(99, 100), gaps[n - 1]]
    };
    WalkResult {
        lag2_200k, esc_200k, lag2_w, esc_w, g_quant, g_cluster: cluster,
        detp_le12, dets_le12, detp_13_64, dets_13_64, detp_any, dets_any,
    }
}

const HEADER: &str = "idx,seed,curve,J,table,lag2_200k,esc_200k,lag2_w0,lag2_w1,lag2_w2,lag2_w3,lag2_w4,lag2_w5,lag2_w6,lag2_w7,lag2_w8,lag2_w9,lag2_w10,lag2_w11,lag2_w12,lag2_w13,lag2_w14,lag2_w15,esc_w0,esc_w1,esc_w2,esc_w3,esc_w4,esc_w5,esc_w6,esc_w7,esc_w8,esc_w9,esc_w10,esc_w11,esc_w12,esc_w13,esc_w14,esc_w15,g_min,g_p10,g_p25,g_p50,g_p75,g_p90,g_p95,g_p99,g_max,g_cluster_max_J,detP_le12,detS_le12,detP_13_64,detS_13_64,detP_any,detS_any";

fn format_row(row: &InputRow, seed: usize, o: &WalkResult) -> String {
    let mut s = String::with_capacity(360);
    write!(s, "{},{},{},{},{},{},{}", row.idx, seed, row.curve, row.j, row.table, o.lag2_200k, o.esc_200k).unwrap();
    for w in 0..16 { write!(s, ",{}", o.lag2_w[w]).unwrap(); }
    for w in 0..16 { write!(s, ",{}", o.esc_w[w]).unwrap(); }
    for q in 0..9 { write!(s, ",{}", o.g_quant[q]).unwrap(); }
    write!(s, ",{},{},{},{},{},{},{}",
        o.g_cluster, o.detp_le12, o.dets_le12, o.detp_13_64, o.dets_13_64,
        o.detp_any, o.dets_any).unwrap();
    s
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let infile = args.get(1).map(String::as_str).unwrap_or("inputs2047.tsv");
    let outfile = args.get(2).map(String::as_str).unwrap_or("rows2047.csv");
    let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);
    let rows = Arc::new(read_inputs(infile));
    let seeds = 3usize;
    let njobs = rows.len() * seeds;
    let cursor = Arc::new(AtomicUsize::new(0));
    let slots: Vec<std::sync::Mutex<Option<String>>> =
        (0..njobs).map(|_| std::sync::Mutex::new(None)).collect();
    let t0 = std::time::Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let rows = Arc::clone(&rows);
            let cursor = Arc::clone(&cursor);
            let slots = &slots;
            scope.spawn(move || loop {
                let k = cursor.fetch_add(1, Ordering::Relaxed);
                if k >= njobs { break; }
                let ri = k / seeds;
                let seed = k % seeds;
                let res = run_walk(&rows[ri], seed);
                let line = format_row(&rows[ri], seed, &res);
                *slots[k].lock().unwrap() = Some(line);
            });
        }
    });
    let mut f = File::create(outfile).expect("create output");
    writeln!(f, "{}", HEADER).unwrap();
    for slot in slots {
        let line = slot.into_inner().unwrap().expect("missing slot result");
        writeln!(f, "{}", line).unwrap();
    }
    eprintln!("T-2047 engine done: rows={} seeds={} runs={} threads={} elapsed_s={:.2}",
        rows.len(), seeds, njobs, threads, t0.elapsed().as_secs_f64());
}
