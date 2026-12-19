// T-1951 DP-spacing sweep engine (fresh no-crate Rust, std only).
// Affine EC arithmetic on y^2 = x^3 + b mod p (j=0, prime order r, cofactor 1).
// Multi-walk (J) DP Pollard rho sharing one table, jump table W=64.
// Two paired arms per (curve, spacing, seed): timeout OFF vs no-DP timeout T=8 spacings.
// Every completed solve is verified by [n_found]P == Q with an independent binary scalar mul.
//
// Usage: engine <curves.txt> <out.tsv> <seeds> <J> <k_filter|all> <ratios|all>
// curves.txt lines: k curve_idx p b r px py
// ratios: 0..5 -> dpbits = k/2 + [-4,-2,-1,0,1,2]  (s/sqrt(r) ~ 1/16,1/4,1/2,1,2,4)

use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const W: usize = 64;
const CAP_MULT: f64 = 20.0;
const DPI: f64 = 3.14159265358979323846;

#[derive(Copy, Clone, Debug, PartialEq)]
struct Pt { x: u64, y: u64 }
impl Pt {
    #[inline(always)] fn inf() -> Pt { Pt { x: u64::MAX, y: 0 } }
    #[inline(always)] fn is_inf(&self) -> bool { self.x == u64::MAX }
}

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

#[derive(Copy, Clone)]
struct Rng { state: u64 }
impl Rng {
    fn new(seed: u64) -> Rng { Rng { state: seed } }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    #[inline(always)]
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

// Binary extended-GCD inverse mod odd prime p (a != 0, a < p).
#[inline(always)]
fn inv_mod(mut a: u64, p: u64) -> u64 {
    if a == 0 { return 0; }
    let mut u = a;
    let mut v = p;
    let mut x1: u64 = 1;
    let mut x2: u64 = 0;
    while u != 1 && v != 1 {
        while (u & 1) == 0 {
            u >>= 1;
            x1 = if (x1 & 1) == 0 { x1 >> 1 } else { (x1 + p) >> 1 };
        }
        while (v & 1) == 0 {
            v >>= 1;
            x2 = if (x2 & 1) == 0 { x2 >> 1 } else { (x2 + p) >> 1 };
        }
        if u >= v {
            u -= v;
            x1 = if x1 >= x2 { x1 - x2 } else { x1 + p - x2 };
        } else {
            v -= u;
            x2 = if x2 >= x1 { x2 - x1 } else { x2 + p - x1 };
        }
    }
    if u == 1 { x1 } else { x2 }
}

#[inline(always)]
fn pt_add(a: Pt, b: &Pt, p: u64) -> Pt {
    if a.is_inf() { return *b; }
    if b.is_inf() { return a; }
    let (x1, y1) = (a.x, a.y);
    let (x2, y2) = (b.x, b.y);
    let l: u64;
    if x1 == x2 {
        if y1 == y2 {
            // doubling
            let num = (3u64 * ((x1 * x1) % p)) % p;
            let den = (2u64 * y1) % p;
            l = (num * inv_mod(den, p)) % p;
        } else {
            return Pt::inf();
        }
    } else {
        let num = (y2 + p - y1) % p;
        let den = (x2 + p - x1) % p;
        l = (num * inv_mod(den, p)) % p;
    }
    let l2 = (l * l) % p;
    let x3 = (l2 + 2 * p - x1 - x2) % p;
    let y3 = (l * ((x1 + p - x3) % p) % p + p - y1) % p;
    Pt { x: x3, y: y3 }
}

fn scalar_mul(mut n: u64, pt: Pt, p: u64) -> Pt {
    let mut res = Pt::inf();
    let mut addend = pt;
    while n > 0 {
        if (n & 1) != 0 { res = pt_add(res, &addend, p); }
        n >>= 1;
        if n > 0 { addend = pt_add(addend, &addend, p); }
    }
    res
}

#[derive(Copy, Clone)]
struct Walker { a: u64, b: u64, pt: Pt, since_dp: u64 }

struct Inc { ia: u64, ib: u64, pt: Pt }

struct Row {
    k: u32, cidx: u32, gid: u32, seed: u32, ri: u32, dpbits: u32, s: u64,
    arm: u32, solved: u32, verified: u32, adds: u64, dps: u64, hits: u64,
    timeouts: u64, retrace: u64, infs: u64, invalid: u64, restarts: u64,
    nfound: u64, cap: u64,
}

fn solve_arm(
    p: u64, r: u64, P: Pt, Q: Pt, incs: &[Inc], init: &[Walker], mut rng: Rng,
    dpbits: u32, timeout: Option<u64>, cap: u64,
) -> (u32, u32, u64, u64, u64, u64, u64, u64, u64, u64, u64) {
    let s = 1u64 << dpbits;
    let mask = s - 1;
    let limit = match timeout { Some(t) => t.saturating_mul(s), None => u64::MAX / 4 };
    let mut walks: Vec<Walker> = init.to_vec();
    let j = walks.len();
    let mut table: HashMap<u64, (u64, u64)> = HashMap::new();
    let mut adds: u64 = 0;
    let mut dps: u64 = 0;
    let mut hits: u64 = 0;
    let mut timeouts: u64 = 0;
    let mut retrace: u64 = 0;
    let mut infs: u64 = 0;
    let mut invalid: u64 = 0;
    let mut restarts: u64 = 0;
    let mut wi: usize = 0;
    let mut nfound: u64 = 0;
    let mut solved = 0u32;
    let mut verified = 0u32;

    loop {
        if adds >= cap { break; }
        let w = &mut walks[wi];
        wi += 1; if wi == j { wi = 0; }
        let st = w.pt.x;
        let idx = ((st.wrapping_mul(0x9E3779B97F4A7C15)) >> 58) as usize & (W - 1);
        let inc = &incs[idx];
        let mut np = pt_add(w.pt, &inc.pt, p);
        w.a += inc.ia; if w.a >= r { w.a -= r; }
        w.b += inc.ib; if w.b >= r { w.b -= r; }
        adds += 1;
        w.since_dp += 1;
        if np.is_inf() {
            infs += 1;
            loop {
                let a = rng.below(r); let b = rng.below(r);
                let pt = pt_add(scalar_mul(a, P, p), &scalar_mul(b, Q, p), p);
                if !pt.is_inf() { w.a = a; w.b = b; w.pt = pt; break; }
            }
            w.since_dp = 0; restarts += 1;
            continue;
        }
        if w.since_dp > limit {
            timeouts += 1;
            loop {
                let a = rng.below(r); let b = rng.below(r);
                let pt = pt_add(scalar_mul(a, P, p), &scalar_mul(b, Q, p), p);
                if !pt.is_inf() { w.a = a; w.b = b; w.pt = pt; break; }
            }
            w.since_dp = 0; restarts += 1;
            continue;
        }
        if (np.x & mask) == 0 {
            dps += 1;
            w.since_dp = 0;
            let key = (np.x << 32) | np.y;
            if let Some(&(a1, b1)) = table.get(&key) {
                hits += 1;
                let da = (w.a + r - a1) % r;
                let db = (w.b + r - b1) % r;
                if db == 0 {
                    if da == 0 { retrace += 1; } else { invalid += 1; }
                    loop {
                        let a = rng.below(r); let b = rng.below(r);
                        let pt = pt_add(scalar_mul(a, P, p), &scalar_mul(b, Q, p), p);
                        if !pt.is_inf() { w.a = a; w.b = b; w.pt = pt; break; }
                    }
                    w.since_dp = 0; restarts += 1;
                    continue;
                } else {
                    let cand = ((r - da) % r * inv_mod(db, r)) % r;
                    if cand != 0 && scalar_mul(cand, P, p) == Q {
                        nfound = cand; solved = 1; verified = 1;
                        break;
                    } else {
                        invalid += 1;
                        loop {
                            let a = rng.below(r); let b = rng.below(r);
                            let pt = pt_add(scalar_mul(a, P, p), &scalar_mul(b, Q, p), p);
                            if !pt.is_inf() { w.a = a; w.b = b; w.pt = pt; break; }
                        }
                        w.since_dp = 0; restarts += 1;
                        continue;
                    }
                }
            } else {
                table.insert(key, (w.a, w.b));
            }
        }
        w.pt = np;
    }
    (solved, verified, adds, dps, hits, timeouts, retrace, infs, invalid, restarts, nfound)
}

struct Curve { k: u32, cidx: u32, gid: u32, p: u64, b: u64, r: u64, px: u64, py: u64 }

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 6 {
        eprintln!("usage: engine curves.txt out.tsv seeds J k_filter(comma or all) ratios(comma or all) [threads] [arms(0,1,both)]");
        std::process::exit(2);
    }
    let curves_path = &args[1];
    let out_path = &args[2];
    let nseeds: u32 = args[3].parse().unwrap();
    let jwalk: usize = args[4].parse().unwrap();
    let kfilter: Vec<u32> = if args[5] == "all" { vec![] } else { args[5].split(',').map(|s| s.parse().unwrap()).collect() };
    let ratios_arg: Vec<u32> = if args.len() > 6 && args[6] != "all" { args[6].split(',').map(|s| s.parse().unwrap()).collect() } else { vec![0,1,2,3,4,5] };
    let nthreads: usize = if args.len() > 7 { args[7].parse().unwrap() } else { 1 };
    let arms_arg = if args.len() > 8 { args[8].as_str() } else { "both" };
    let timeout_t: u64 = if args.len() > 9 { args[9].parse().unwrap() } else { 8 };
    let cap_mult: f64 = if args.len() > 10 { args[10].parse().unwrap() } else { 20.0 };
    let seed_offset: u32 = if args.len() > 11 { args[11].parse().unwrap() } else { 0 };
    let cidx_filter: Option<u32> = if args.len() > 12 { Some(args[12].parse().unwrap()) } else { None };

    let mut curves: Vec<Curve> = Vec::new();
    let f = File::open(curves_path).unwrap();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') { continue; }
        let v: Vec<u64> = t.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let k = v[0] as u32;
        if !kfilter.is_empty() && !kfilter.contains(&k) { continue; }
        if let Some(cf) = cidx_filter { if v[1] as u32 != cf { continue; } }
        let gid = curves.len() as u32;
        curves.push(Curve { k, cidx: v[1] as u32, gid, p: v[2], b: v[3], r: v[4], px: v[5], py: v[6] });
    }

    struct Task { ci: usize, ri: u32, si: u32 }
    let mut tasks: Vec<Task> = Vec::new();
    for ri in ratios_arg.iter() {
        for si in 0..nseeds {
            for ci in 0..curves.len() {
                tasks.push(Task { ci, ri: *ri, si: si + seed_offset });
            }
        }
    }
    eprintln!("curves={} tasks={} threads={}", curves.len(), tasks.len(), nthreads);

    let rows: Mutex<Vec<Row>> = Mutex::new(Vec::with_capacity(tasks.len() * 2));
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..nthreads {
            scope.spawn(|| {
                let mut local: Vec<Row> = Vec::new();
                loop {
                    let ti = next.fetch_add(1, Ordering::Relaxed);
                    if ti >= tasks.len() { break; }
                    let t = &tasks[ti];
                    let c = &curves[t.ci];
                    let p = c.p; let r = c.r;
                    let P = Pt { x: c.px, y: c.py };
                    let dpbits: u32 = {
                        let base = (c.k / 2) as i32;
                        let off = [-4i32, -2, -1, 0, 1, 2][t.ri as usize];
                        (base + off) as u32
                    };
                    let s = 1u64 << dpbits;
                    let theory = (DPI * (r as f64) / 2.0).sqrt();
                    let cap = (cap_mult * theory).round() as u64;
                    let base_seed = mix64(((c.k as u64) << 56) ^ ((c.cidx as u64) << 40) ^ ((t.ri as u64) << 32) ^ ((t.si as u64) << 16) ^ 0x1951u64);
                    let mut rng = Rng::new(base_seed);
                    let n = 1 + rng.below(r - 1);
                    let Q = scalar_mul(n, P, p);
                    let mut incs: Vec<Inc> = Vec::with_capacity(W);
                    while incs.len() < W {
                        let ia = rng.below(r); let ib = rng.below(r);
                        let ip = pt_add(scalar_mul(ia, P, p), &scalar_mul(ib, Q, p), p);
                        if ip.is_inf() { continue; }
                        incs.push(Inc { ia, ib, pt: ip });
                    }
                    let mut init: Vec<Walker> = Vec::with_capacity(jwalk);
                    while init.len() < jwalk {
                        let a = rng.below(r); let b = rng.below(r);
                        let pt = pt_add(scalar_mul(a, P, p), &scalar_mul(b, Q, p), p);
                        if pt.is_inf() { continue; }
                        init.push(Walker { a, b, pt, since_dp: 0 });
                    }
                    // Arm 0: timeout OFF (limit infinite). Arm 1: timeout T=8 spacings.
                    let arms: &[u32] = match arms_arg { "0" => &[0], "1" => &[1], _ => &[0,1] };
                    for &arm in arms {
                        let to = if arm == 1 { Some(timeout_t) } else { None };
                        let (solved, verified, adds, dps, hits, timeouts, retrace, infs, invalid, restarts, nfound) =
                            solve_arm(p, r, P, Q, &incs, &init, rng, dpbits, to, cap);
                        if solved == 1 && (verified != 1 || adds > cap || nfound != n) { eprintln!("BUG solved/verified/nfound"); std::process::exit(9); }
                        if solved == 0 && (verified != 0 || nfound != 0) { eprintln!("BUG unsolved fields"); std::process::exit(9); }
                        local.push(Row { k: c.k, cidx: c.cidx, gid: c.gid, seed: t.si, ri: t.ri,
                            dpbits, s, arm, solved, verified, adds, dps, hits, timeouts, retrace, infs,
                            invalid, restarts, nfound, cap });
                    }
                }
                let mut g = rows.lock().unwrap();
                g.extend(local);
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort_by_key(|r| (r.gid, r.ri, r.seed, r.arm));
    let f = File::create(out_path).unwrap();
    let mut w = BufWriter::new(f);
    writeln!(w, "k\tcidx\tgid\tseed\tri\tdpbits\ts\tarm\tsolved\tverified\tadds\tdps\thits\ttimeouts\tretrace\tinfs\tinvalid\trestarts\tnfound\tcap").unwrap();
    let mut nsolved = 0u64; let mut nver = 0u64;
    for r in rows.iter() {
        nsolved += r.solved as u64; nver += r.verified as u64;
        writeln!(w, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.k, r.cidx, r.gid, r.seed, r.ri, r.dpbits, r.s, r.arm, r.solved, r.verified,
            r.adds, r.dps, r.hits, r.timeouts, r.retrace, r.infs, r.invalid, r.restarts, r.nfound, r.cap).unwrap();
    }
    eprintln!("rows={} solved={} verified={}", rows.len(), nsolved, nver);
}
