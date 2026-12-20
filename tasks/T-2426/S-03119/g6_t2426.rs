// Fresh no-peer-code scalar-class G6 engine for T-2426 (salts start0/219/220).
// Model: mu6 canonical fold in Z_r, mix64 mod-J index for non-escape steps,
// index+1 escape on repeat at lag 2..12 with history reset, SplitMix64 offsets,
// passive sustained-3P period detector P=1..64, 16M additions per run.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

const K1: u64 = 0x9e3779b97f4a7c15;
const K2: u64 = 0xd1b54a32d192ed03;
const K3: u64 = 0x94d049bb133111eb;
const K4: u64 = 0xbf58476d1ce4e5b9;
const K5: u64 = 0xdb4f0b9175ae2165;
const K6: u64 = 0xa0761d6478bd642f;
const CA_TAG: u64 = 0x63615f73656564;
const CB_TAG: u64 = 0x63625f73656564;
const START0: u64 = 0x5354415254;
const SALT400: u64 = 0x53414c545f343030;
const STEPS: u64 = 16_000_000;
const WIN: u64 = 1_000_000;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(K1);
    z = (z ^ (z >> 30)).wrapping_mul(K4);
    z = (z ^ (z >> 27)).wrapping_mul(K3);
    z ^ (z >> 31)
}
#[inline(always)]
fn mul_mod(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}
#[inline(always)]
fn fold(s: u64, r: u64, lam: u64, lam2: u64) -> u64 {
    let mut m = if s == 0 { 0 } else { s.min(r - s) };
    let a = mul_mod(s, lam, r);
    if a != 0 { let v = a.min(r - a); if v < m { m = v; } }
    let b = mul_mod(s, lam2, r);
    if b != 0 { let v = b.min(r - b); if v < m { m = v; } }
    m
}

struct Spec {
    idx: usize,
    curve: u64,
    j: usize,
    table: u64,
    r: u64,
    lam: u64,
}

struct Out {
    detp: u32,
    dets: u64,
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
}

fn run_one(curve: u64, j: usize, table: u64, r: u64, lam: u64, start_const: u64) -> Out {
    let lam2 = mul_mod(lam, lam, r);
    let base = 19562026u64
        ^ ((curve + 1).wrapping_mul(K1))
        ^ ((j as u64).wrapping_mul(K2))
        ^ ((table + 1).wrapping_mul(K3));
    let ca = mix64(base ^ CA_TAG);
    let cb = mix64(base.rotate_left(23) ^ CB_TAG);
    let mut offs = Vec::with_capacity(j);
    for jj in 0..j {
        let h1 = mix64(ca ^ ((jj as u64 + 1).wrapping_mul(K5)));
        let h2 = mix64(cb ^ ((jj as u64 + 1).wrapping_mul(K6)));
        let mut v = (h1 ^ h2) % r;
        if v == 0 { v = 1; }
        offs.push(v);
    }
    let s0raw = mix64(ca ^ cb.rotate_left(17) ^ start_const);
    let s = 1 + (s0raw % (r - 1));
    let mut state = fold(s, r, lam, lam2);
    assert!(state != 0);

    let mut hist = [0u64; 12];
    let mut hist_len = 0usize;
    let mut last_idx = 0usize;
    let mut recent = [0u64; 65];
    let mut rec_len = 0usize;
    let mut match_run = [0u32; 65];
    let mut detp = 0u32;
    let mut dets = 0u64;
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

    for step in 1..=STEPS {
        let lim = if hist_len < 12 { hist_len } else { 12 };
        let mut found = 0usize;
        let mut l = 2usize;
        while l <= lim {
            if hist[l - 1] == state { found = l; break; }
            l += 1;
        }
        let idx: usize;
        if found != 0 {
            idx = (last_idx + 1) % j;
            esc_tot += 1;
            if found == 2 { lag2_tot += 1; }
        } else {
            idx = (mix64(state) % (j as u64)) as usize;
        }
        let mut sum = state + offs[idx];
        if sum >= r { sum -= r; }
        let next = fold(sum, r, lam, lam2);
        if found != 0 {
            hist_len = 1;
            hist[0] = state;
        } else {
            let nl = if hist_len < 12 { hist_len + 1 } else { 12 };
            let mut k = nl - 1;
            while k >= 1 { hist[k] = hist[k - 1]; k -= 1; }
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
        if step == 200_000 { lag2_200k = lag2_tot; esc_200k = esc_tot; }
        if step == 4_000_000 { lag2_4m = lag2_tot; esc_4m = esc_tot; }
        if step == 8_000_000 { lag2_8m = lag2_tot; esc_8m = esc_tot; }

        let shift = if rec_len < 64 { rec_len } else { 64 };
        let mut k = shift;
        while k >= 1 { recent[k] = recent[k - 1]; k -= 1; }
        recent[0] = state;
        if rec_len < 65 { rec_len += 1; }
        let mut p = 1usize;
        while p <= 64 {
            if rec_len > p && recent[0] == recent[p] {
                match_run[p] += 1;
                if match_run[p] >= 3 * p as u32 && detp == 0 {
                    detp = p as u32;
                    dets = step;
                }
            } else {
                match_run[p] = 0;
            }
            p += 1;
        }
    }
    Out { detp, dets, lag2_200k, esc_200k, lag2_4m, esc_4m, lag2_8m, esc_8m,
          lag2_16m: lag2_tot, esc_16m: esc_tot, lag2_w, esc_w }
}

fn parse_specs(path: &str) -> Vec<Spec> {
    let f = File::open(path).expect("open specs");
    let mut out = Vec::new();
    for (ln, line) in BufReader::new(f).lines().enumerate() {
        let line = line.unwrap();
        if ln == 0 || line.trim().is_empty() { continue; }
        let f: Vec<&str> = line.split(',').collect();
        if f.len() == 6 {
            out.push(Spec {
                idx: f[0].parse().unwrap(), curve: f[1].parse().unwrap(),
                j: f[2].parse().unwrap(), table: f[3].parse().unwrap(),
                r: f[4].parse().unwrap(), lam: f[5].parse().unwrap(),
            });
        } else {
            out.push(Spec {
                idx: f[0].parse().unwrap(), curve: f[3].parse().unwrap(),
                j: f[4].parse().unwrap(), table: f[5].parse().unwrap(),
                r: f[6].parse().unwrap(), lam: f[7].parse().unwrap(),
            });
        }
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("");
    if mode == "validate" {
        let specs = parse_specs(&args[2]);
        let ck_path = &args[3];
        let f = File::open(ck_path).expect("open checkpoints");
        let mut ck = Vec::new();
        for (ln, line) in BufReader::new(f).lines().enumerate() {
            let line = line.unwrap();
            if ln == 0 || line.trim().is_empty() { continue; }
            let f: Vec<&str> = line.split(',').collect();
            ck.push((
                f[6].parse::<u64>().unwrap(), f[7].parse::<u64>().unwrap(),
                f[8].parse::<u64>().unwrap(), f[9].parse::<u64>().unwrap(),
                f[10].parse::<u64>().unwrap(), f[11].parse::<u64>().unwrap(),
            ));
        }
        assert_eq!(specs.len(), ck.len());
        let mut checks = 0u64;
        let mut mism = 0u64;
        let mut bad_rows = 0u64;
        for (sp, c) in specs.iter().zip(ck.iter()) {
            let o = run_one(sp.curve, sp.j, sp.table, sp.r, sp.lam, START0);
            let got = [o.lag2_200k, o.esc_200k, o.lag2_4m, o.esc_4m, o.lag2_16m, o.esc_16m];
            let exp = [c.0, c.1, c.2, c.3, c.4, c.5];
            let mut rowbad = false;
            for k in 0..6 {
                checks += 1;
                if got[k] != exp[k] { mism += 1; rowbad = true; }
            }
            if rowbad { bad_rows += 1; }
        }
        println!("{{\"validation_checks\":{},\"validation_mismatches\":{},\"bad_rows\":{}}}", checks, mism, bad_rows);
    } else if mode == "spot" {
        let specs = parse_specs(&args[2]);
        let f = File::open(&args[3]).expect("open salt specs");
        let mut n = 0u64;
        for (ln, line) in BufReader::new(f).lines().enumerate() {
            let line = line.unwrap();
            if ln == 0 || line.trim().is_empty() { continue; }
            let g: Vec<&str> = line.split(',').collect();
            let si: usize = g[0].parse().unwrap();
            let salt: u64 = g[6].parse().unwrap();
            let sp = &specs[si];
            let o = run_one(sp.curve, sp.j, sp.table, sp.r, sp.lam, salt);
            println!("{},{},{},{}", sp.idx, sp.j, o.lag2_16m, o.detp);
            n += 1;
        }
        eprintln!("spot_rows={}", n);
    } else if mode == "run" {
        let specs = Arc::new(parse_specs(&args[2]));
        let nsalts: usize = args[3].parse().unwrap(); // 8 new salts SALT_400..407
        let outpath = args[4].clone();
        let nthreads: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(16);
        let njobs = specs.len() * nsalts;
        let next = Arc::new(AtomicUsize::new(0));
        let slots: Vec<std::sync::Mutex<Option<String>>> = (0..njobs).map(|_| std::sync::Mutex::new(None)).collect();
        let t0 = std::time::Instant::now();
        std::thread::scope(|scope| {
            for _ in 0..nthreads {
                let specs = Arc::clone(&specs);
                let next = Arc::clone(&next);
                let slots = &slots;
                scope.spawn(move || loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= njobs { break; }
                    let si = k / nsalts;
                    let salt_i = k % nsalts;
                    let sp = &specs[si];
                    let salt_const = match salt_i { 0 => START0, 1 => 0x53414c545f323139u64, _ => 0x53414c545f323230u64 };
                    let o = run_one(sp.curve, sp.j, sp.table, sp.r, sp.lam, salt_const);
                    let mut s = String::with_capacity(600);
                    use std::fmt::Write as FW;
                    write!(s, "{},{},{},{},{},{},{},{},{}", sp.idx, sp.curve, sp.j, sp.table,
                           salt_i, o.detp, o.dets, o.lag2_16m, o.esc_16m).unwrap();
                    write!(s, ",{},{}", o.lag2_4m, o.lag2_8m).unwrap();
                    for w in 0..16 { write!(s, ",{}", o.lag2_w[w]).unwrap(); }
                    for w in 0..16 { write!(s, ",{}", o.esc_w[w]).unwrap(); }
                    *slots[k].lock().unwrap() = Some(s);
                });
            }
        });
        let mut f = File::create(&outpath).expect("create out");
        writeln!(f, "idx,curve,J,table,salt,detp,dets,lag2_16m,esc_16m,lag2_4m,lag2_8m,lag2_w0,lag2_w1,lag2_w2,lag2_w3,lag2_w4,lag2_w5,lag2_w6,lag2_w7,lag2_w8,lag2_w9,lag2_w10,lag2_w11,lag2_w12,lag2_w13,lag2_w14,lag2_w15,esc_w0,esc_w1,esc_w2,esc_w3,esc_w4,esc_w5,esc_w6,esc_w7,esc_w8,esc_w9,esc_w10,esc_w11,esc_w12,esc_w13,esc_w14,esc_w15").unwrap();
        for slot in slots { writeln!(f, "{}", slot.into_inner().unwrap().expect("missing")).unwrap(); }
        eprintln!("done jobs={} elapsed_s={:.2}", njobs, t0.elapsed().as_secs_f64());
    } else {
        eprintln!("usage: g6_t2264 validate specs.tsv checkpoints.csv | run specs.tsv 8 out.csv [threads]");
    }
}
