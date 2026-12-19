// T-1977 baseline DP-rho resource measurement engine (fresh code for this task).
// Elliptic curve affine arithmetic modulo 24-bit primes, fixed random jump table
// of size J with jumps G_i = c_i P + d_i Q, w lockstep walkers sharing one DP table,
// distinguished points when (x mod 2^DB) == 0, trail cap = capmult * 2^DB steps
// since the last DP, and reseed on cap/rare degenerate step.
//
// No peer code is executed or linked. Montgomery/Jacobian helpers are our own
// implementation written for this task; the main walk uses affine batch inversion.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

#[inline(always)]
fn splitmix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D049BB133111EB);
    x ^ (x >> 31)
}

#[inline(always)]
fn next_rand(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    splitmix(*state)
}

#[inline(always)]
fn addp(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline(always)]
fn subp(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

#[inline(always)]
fn mulp(a: u64, b: u64, p: u64) -> u64 {
    (((a as u128) * (b as u128)) % (p as u128)) as u64
}

fn pow_mod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64 % m;
    b %= m;
    while e != 0 {
        if (e & 1) != 0 {
            r = mulp(r, b, m);
        }
        b = mulp(b, b, m);
        e >>= 1;
    }
    r
}

#[inline]
fn invp(a: u64, p: u64) -> u64 {
    pow_mod(a, p - 2, p)
}

#[inline(always)]
fn addm(a: u64, b: u64, r: u64) -> u64 {
    let s = a + b;
    if s >= r { s - r } else { s }
}

#[inline(always)]
fn subm(a: u64, b: u64, r: u64) -> u64 {
    if a >= b { a - b } else { a + r - b }
}

#[inline(always)]
fn mulm(a: u64, b: u64, r: u64) -> u64 {
    (((a as u128) * (b as u128)) % (r as u128)) as u64
}

type Pt = (u64, u64);

#[inline]
fn aff_add(P: Option<Pt>, Q: Option<Pt>, p: u64, a: u64) -> Option<Pt> {
    let (x1, y1) = match P { None => return Q, Some(v) => v };
    let (x2, y2) = match Q { None => return P, Some(v) => v };
    let lam = if x1 == x2 {
        if addp(y1, y2, p) == 0 {
            return None;
        }
        let num = addp(mulp(mulp(x1, x1, p), 3, p), a, p);
        let den = addp(y1, y1, p);
        mulp(num, invp(den, p), p)
    } else {
        mulp(subp(y2, y1, p), invp(subp(x2, x1, p), p), p)
    };
    let x3 = subp(subp(mulp(lam, lam, p), x1, p), x2, p);
    let y3 = subp(mulp(lam, subp(x1, x3, p), p), y1, p);
    Some((x3, y3))
}

#[inline]
fn jac_add_aff(p: u64, a: u64, j: (u64, u64, u64), q: Pt) -> (u64, u64, u64) {
    let (x1, y1, z1) = j;
    let (x2, y2) = q;
    if z1 == 0 {
        return (x2, y2, 1);
    }
    let z1z1 = mulp(z1, z1, p);
    let u2 = mulp(x2, z1z1, p);
    let s2 = mulp(y2, mulp(z1, z1z1, p), p);
    let h = subp(u2, x1, p);
    if h == 0 {
        if s2 == y1 {
            let iz = invp(z1, p);
            let iz2 = mulp(iz, iz, p);
            let ax = mulp(x1, iz2, p);
            let ay = mulp(y1, mulp(iz2, iz, p), p);
            match aff_add(Some((ax, ay)), Some(q), p, a) {
                Some((rx, ry)) => return (rx, ry, 1),
                None => return (0, 0, 0),
            }
        } else {
            return (0, 0, 0);
        }
    }
    let hh = mulp(h, h, p);
    let i = addp(addp(hh, hh, p), addp(hh, hh, p), p);
    let jj = mulp(h, i, p);
    let d = subp(s2, y1, p);
    let r = addp(d, d, p);
    let v = mulp(x1, i, p);
    let x3 = subp(subp(mulp(r, r, p), jj, p), addp(v, v, p), p);
    let y1jj = mulp(y1, jj, p);
    let y3 = subp(mulp(r, subp(v, x3, p), p), addp(y1jj, y1jj, p), p);
    let zh = addp(z1, h, p);
    let z3 = subp(subp(mulp(zh, zh, p), z1z1, p), hh, p);
    (x3, y3, z3)
}

// Precomputed nibble tables for [c]P and [d]Q with 24-bit scalars.
struct Basis {
    p: u64,
    a: u64,
    r: u64,
    tp: [[Option<Pt>; 16]; NIB],
    tq: [[Option<Pt>; 16]; NIB],
    q_aff: Pt,
}

fn make_half_tables(base: Pt, p: u64, a: u64) -> [[Option<Pt>; 16]; NIB] {
    let mut out = [[None; 16]; NIB];
    let mut cur = Some(base);
    for wi in 0..NIB {
        out[wi][0] = None;
        out[wi][1] = cur;
        for u in 2..16 {
            out[wi][u] = aff_add(out[wi][u - 1], cur, p, a);
        }
        let mut b16 = cur;
        for _ in 0..4 {
            b16 = aff_add(b16, b16, p, a);
        }
        cur = b16;
    }
    out
}

#[inline]
fn combine(tp: &[[Option<Pt>; 16]; NIB], tq: &[[Option<Pt>; 16]; NIB], p: u64, a: u64, mut c: u64, mut d: u64) -> Option<Pt> {
    let mut acc = (0u64, 0u64, 0u64);
    for wi in 0..NIB {
        let u = (c & 15) as usize;
        let v = (d & 15) as usize;
        c >>= 4;
        d >>= 4;
        if u != 0 {
            if let Some(q) = tp[wi][u] {
                acc = jac_add_aff(p, a, acc, q);
            }
        }
        if v != 0 {
            if let Some(q) = tq[wi][v] {
                acc = jac_add_aff(p, a, acc, q);
            }
        }
    }
    if acc.2 == 0 {
        return None;
    }
    let iz = invp(acc.2, p);
    let iz2 = mulp(iz, iz, p);
    Some((mulp(acc.0, iz2, p), mulp(acc.1, mulp(iz2, iz, p), p)))
}

struct JumpTable {
    jx: Vec<u64>,
    jy: Vec<u64>,
    jc: Vec<u64>,
    jd: Vec<u64>,
}

struct TargetPrep {
    bits: u32,
    cell_curve: u32,
    rep: u32,
    p: u64,
    a: u64,
    b: u64,
    r: u64,
    px: u64,
    py: u64,
    target: u64,
    basis: Basis,
    jump16: JumpTable,
    jump64: JumpTable,
    jump256: JumpTable,
}

fn build_jump(b: &Basis, jt: usize, curve: u32, rep: u32) -> JumpTable {
    let seed0 = splitmix(0x1977_2026_1219u64 ^ ((curve as u64) << 40) ^ ((rep as u64) << 16) ^ (jt as u64));
    let mut jx = vec![0u64; jt];
    let mut jy = vec![0u64; jt];
    let mut jc = vec![0u64; jt];
    let mut jd = vec![0u64; jt];
    for i in 0..jt {
        let h1 = splitmix(seed0 ^ ((i as u64).wrapping_mul(0x9E3779B97F4A7C15)));
        let h2 = splitmix(h1 ^ 0xD1B54A32D192ED03u64);
        let mut c = h1 % b.r;
        let d = h2 % b.r;
        if c == 0 && d == 0 {
            c = 1;
        }
        let pt = combine(&b.tp, &b.tq, b.p, b.a, c, d).expect("jump point finite");
        jx[i] = pt.0;
        jy[i] = pt.1;
        jc[i] = c;
        jd[i] = d;
    }
    JumpTable { jx, jy, jc, jd }
}

fn prepare_target(p: u64, a: u64, bcoef: u64, r: u64, px: u64, py: u64, target: u64, curve: u32, rep: u32) -> TargetPrep {
    let tp = make_half_tables((px, py), p, a);
    let dummy = [[None; 16]; NIB];
    let q_aff = combine(&tp, &dummy, p, a, target, 0).expect("Q finite");
    let tq = make_half_tables(q_aff, p, a);
    let basis = Basis { p, a, r, tp, tq, q_aff };
    let jump16 = build_jump(&basis, 16, curve, rep);
    let jump64 = build_jump(&basis, 64, curve, rep);
    let jump256 = build_jump(&basis, 256, curve, rep);
    TargetPrep { bits: 0, cell_curve: curve, rep, p, a, b: bcoef, r, px, py, target, basis, jump16, jump64, jump256 }
}

impl TargetPrep {
    fn jump(&self, jt: usize) -> &JumpTable {
        match jt {
            16 => &self.jump16,
            64 => &self.jump64,
            256 => &self.jump256,
            _ => panic!("unsupported J {}", jt),
        }
    }
    fn verify_kp(&self, k: u64) -> bool {
        let kk = k % self.r;
        match combine(&self.basis.tp, &self.basis.tq, self.p, self.a, kk, 0) {
            Some(pt) => pt == self.basis.q_aff,
            None => false,
        }
    }
}

const TSIZE: usize = 1 << 18;
const TMASK: usize = TSIZE - 1;
const NIB: usize = 9;

struct Scratch {
    gen: Vec<u32>,
    key: Vec<u64>,
    keyy: Vec<u64>,
    ca: Vec<u64>,
    cb: Vec<u64>,
    cur: u32,
    // walker arrays for up to 32 walkers
    wx: [u64; 64],
    wy: [u64; 64],
    wa: [u64; 64],
    wb: [u64; 64],
    since: [u64; 64],
    idx: [u16; 64],
    den: [u64; 64],
    invd: [u64; 64],
    pref: [u64; 64],
    degen: [bool; 64],
}

#[derive(Clone, Copy)]
struct Row {
    bits: u32,
    cell: u32,
    curve: u32,
    rep: u32,
    solved: u32,
    ok: u32,
    k: u64,
    adds: u64,
    rounds: u64,
    entries: u64,
    dps: u64,
    useless: u64,
    capped: u64,
    degen: u64,
}

impl Scratch {
    fn new() -> Scratch {
        Scratch {
            gen: vec![0u32; TSIZE],
            key: vec![0u64; TSIZE],
            keyy: vec![0u64; TSIZE],
            ca: vec![0u64; TSIZE],
            cb: vec![0u64; TSIZE],
            cur: 0,
            wx: [0; 64], wy: [0; 64], wa: [0; 64], wb: [0; 64],
            since: [0; 64], idx: [0; 64], den: [0; 64], invd: [0; 64],
            pref: [0; 64], degen: [false; 64],
        }
    }
    fn next_gen(&mut self) {
        self.cur = self.cur.wrapping_add(1);
        if self.cur == 0 {
            for v in self.gen.iter_mut() { *v = 0; }
            self.cur = 1;
        }
    }
    #[inline]
    fn reseed(&mut self, pr: &TargetPrep, rng: &mut u64, j: usize) -> bool {
        loop {
            let a = next_rand(rng) % pr.r;
            let b = next_rand(rng) % pr.r;
            if a == 0 && b == 0 { continue; }
            if let Some((x, y)) = combine(&pr.basis.tp, &pr.basis.tq, pr.p, pr.a, a, b) {
                self.wx[j] = x; self.wy[j] = y;
                self.wa[j] = a; self.wb[j] = b;
                self.since[j] = 0;
                return true;
            }
        }
    }

    fn run_cell(&mut self, pr: &TargetPrep, cell: u32, db: u32, jt: usize, w: usize, capmult: u64, seed: u64) -> Row {
        let p = pr.p;
        let r = pr.r;
        let mask = (1u64 << db) - 1;
        let cap = capmult << db;
        let jtab = pr.jump(jt);
        let mut rng = splitmix(seed);
        self.next_gen();
        let curgen = self.cur;
        let mut adds = 0u64;
        let mut rounds = 0u64;
        let mut entries = 0u64;
        let mut dps = 0u64;
        let mut useless = 0u64;
        let mut capped = 0u64;
        let mut degen = 0u64;
        let mut solved = false;
        let mut kout = 0u64;
        for j in 0..w {
            self.reseed(pr, &mut rng, j);
        }
        // generous bound: 400 x (one-walker leading term + 4 w trail lengths + 1000)
        let sr = (r as f64).sqrt().ceil() as u64;
        let max_rounds = 400u64 * (sr / (w as u64) + 4 * (1u64 << db) + 1000);
        while rounds < max_rounds && !solved {
            rounds += 1;
            for j in 0..w {
                let i0 = (splitmix(self.wx[j] ^ 0xA0761D6478BD642Fu64) % (jt as u64)) as usize;
                self.idx[j] = i0 as u16;
                let dx = subp(jtab.jx[i0], self.wx[j], p);
                if dx == 0 {
                    self.degen[j] = true;
                    self.den[j] = 1;
                } else {
                    self.degen[j] = false;
                    self.den[j] = dx;
                }
            }
            // batch inversion of w denominators
            self.pref[0] = self.den[0];
            for j in 1..w {
                self.pref[j] = mulp(self.pref[j - 1], self.den[j], p);
            }
            let mut acc = invp(self.pref[w - 1], p);
            for j in (1..w).rev() {
                self.invd[j] = mulp(acc, self.pref[j - 1], p);
                acc = mulp(acc, self.den[j], p);
            }
            self.invd[0] = acc;

            for j in 0..w {
                if self.degen[j] {
                    degen += 1;
                    self.reseed(pr, &mut rng, j);
                    continue;
                }
                let idx = self.idx[j] as usize;
                let x1 = self.wx[j];
                let y1 = self.wy[j];
                let x2 = jtab.jx[idx];
                let y2 = jtab.jy[idx];
                let lam = mulp(subp(y2, y1, p), self.invd[j], p);
                let nx = subp(subp(mulp(lam, lam, p), x1, p), x2, p);
                let ny = subp(mulp(lam, subp(x1, nx, p), p), y1, p);
                adds += 1;
                let na = addm(self.wa[j], jtab.jc[idx], r);
                let nb = addm(self.wb[j], jtab.jd[idx], r);
                let mut isdp = false;
                if (nx & mask) == 0 {
                    isdp = true;
                    dps += 1;
                    let key = nx;
                    let keyy = ny;
                    let mut slot = (splitmix(key ^ keyy.rotate_left(23) ^ 0x9E3779B97F4A7C15u64) as usize) & TMASK;
                    loop {
                        if self.gen[slot] != curgen {
                            self.gen[slot] = curgen;
                            self.key[slot] = key;
                            self.keyy[slot] = keyy;
                            self.ca[slot] = na;
                            self.cb[slot] = nb;
                            entries += 1;
                            break;
                        } else if self.key[slot] == key && self.keyy[slot] == keyy {
                            let a0 = self.ca[slot];
                            let b0 = self.cb[slot];
                            if b0 == nb {
                                useless += 1;
                            } else {
                                let num = subm(a0, na, r);
                                let den = subm(nb, b0, r);
                                kout = mulm(num, pow_mod(den, r - 2, r), r);
                                solved = true;
                            }
                            break;
                        } else {
                            slot = (slot + 1) & TMASK;
                        }
                    }
                    if solved { break; }
                }
                self.wx[j] = nx;
                self.wy[j] = ny;
                self.wa[j] = na;
                self.wb[j] = nb;
                if isdp {
                    self.since[j] = 0;
                } else {
                    self.since[j] += 1;
                    if self.since[j] >= cap {
                        capped += 1;
                        self.reseed(pr, &mut rng, j);
                    }
                }
            }
        }
        let ok = if solved && pr.verify_kp(kout) { 1 } else { 0 };
        Row {
            bits: pr.bits,
            cell,
            curve: pr.cell_curve,
            rep: pr.rep,
            solved: if solved { 1 } else { 0 },
            ok,
            k: kout,
            adds,
            rounds,
            entries,
            dps,
            useless,
            capped,
            degen,
        }
    }
}

struct Job {
    cell: u32,
    bits: u32,
    curve: u32,
    rep: u32,
    db: u32,
    jt: u32,
    w: u32,
    capmult: u64,
    cap: u64,
    seed: u64,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("usage: baseline_rho <targets.tsv> <configs.tsv> <out.tsv> [threads]");
        std::process::exit(2);
    }
    let targets_path = &args[1];
    let configs_path = &args[2];
    let out_path = &args[3];
    let threads: usize = if args.len() > 4 { args[4].parse().unwrap() } else { 8 };

    // targets.tsv: bits curve rep target p a b r px py
    let f = File::open(targets_path).expect("open targets");
    let mut preps: Vec<TargetPrep> = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        if line.trim().is_empty() { continue; }
        let t: Vec<&str> = line.trim().split('\t').collect();
        assert!(t.len() >= 10, "targets row");
        let g = |i: usize| t[i].parse::<u64>().unwrap();
        let bits = g(0) as u32;
        let curve = g(1) as u32;
        let rep = g(2) as u32;
        let target = g(3);
        let p = g(4); let a = g(5); let b = g(6); let r = g(7);
        let px = g(8); let py = g(9);
        let mut pr = prepare_target(p, a, b, r, px, py, target, curve, rep);
        pr.bits = bits;
        preps.push(pr);
    }
    preps.sort_by_key(|pr| (pr.bits, pr.cell_curve, pr.rep));
    let n_reps = 80usize;
    eprintln!("prepared {} targets", preps.len());
    // configs.tsv: cell bits db jt w capmult cap
    let f = File::open(configs_path).expect("open configs");
    let mut configs: Vec<(u32, u32, u32, u32, u32, u64, u64)> = Vec::new();
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        if line.trim().is_empty() { continue; }
        let t: Vec<&str> = line.trim().split('\t').collect();
        assert!(t.len() >= 7, "configs row");
        let g = |i: usize| t[i].parse::<u64>().unwrap();
        configs.push((g(0) as u32, g(1) as u32, g(2) as u32, g(3) as u32, g(4) as u32, g(5), g(6)));
    }
    configs.sort_by_key(|c| c.0);
    let bits_order = [24u32, 32u32, 36u32];
    let mut jobs: Vec<Job> = Vec::new();
    for &(cell, bits, db, jt, w, capmult, cap) in &configs {
        let bi = bits_order.iter().position(|&x| x == bits).expect("bits order");
        let start = bi * 400usize;
        for pr in &preps[start..start + 400] {
            let seed = splitmix(0x2052_1977_0000u64
                ^ ((cell as u64) << 48)
                ^ ((bits as u64) << 40)
                ^ ((pr.cell_curve as u64) << 24)
                ^ ((pr.rep as u64) << 8) ^ 0xC0FFEEu64);
            jobs.push(Job { cell, bits, curve: pr.cell_curve, rep: pr.rep, db, jt, w, capmult, cap, seed });
        }
    }
    eprintln!("running {} jobs on {} threads", jobs.len(), threads);
    let preps = Arc::new(preps);
    let jobs = Arc::new(jobs);
    let next = Arc::new(AtomicUsize::new(0));
    let results: Arc<Mutex<Vec<Option<Row>>>> = Arc::new(Mutex::new(vec![None; jobs.len()]));
    let done = Arc::new(AtomicUsize::new(0));
    let start = Instant::now();
    let mut handles = Vec::new();
    for _ in 0..threads.max(1) {
        let preps = Arc::clone(&preps);
        let jobs = Arc::clone(&jobs);
        let next = Arc::clone(&next);
        let results = Arc::clone(&results);
        let done = Arc::clone(&done);
        handles.push(std::thread::spawn(move || {
            let mut sc = Scratch::new();
            loop {
                let ji = next.fetch_add(1, Ordering::SeqCst);
                if ji >= jobs.len() { break; }
                let job = &jobs[ji];
                let bi = bits_order.iter().position(|&x| x == job.bits).unwrap();
                let ti = bi * 400usize + (job.curve as usize) * n_reps + (job.rep as usize);
                let pr = &preps[ti];
                let row = sc.run_cell(pr, job.cell, job.db, job.jt as usize, job.w as usize, job.capmult, job.seed);
                results.lock().unwrap()[ji] = Some(row);
                let d = done.fetch_add(1, Ordering::SeqCst) + 1;
                if d % 400 == 0 || d == jobs.len() {
                    eprintln!("done {}/{} jobs elapsed {:.1}s", d, jobs.len(), start.elapsed().as_secs_f64());
                }
            }
        }));
    }
    for h in handles { h.join().unwrap(); }
    let res = results.lock().unwrap();
    let fo = File::create(out_path).expect("create out");
    let mut wtr = BufWriter::new(fo);
    writeln!(wtr, "bits\tcell\tcurve\trep\tsolved\tok\tk\tadds\trounds\tentries\tdps\tuseless\tcapped\tdegen").unwrap();
    for r in res.iter() {
        if let Some(r) = r {
            writeln!(wtr, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                r.bits, r.cell, r.curve, r.rep, r.solved, r.ok, r.k, r.adds, r.rounds,
                r.entries, r.dps, r.useless, r.capped, r.degen).unwrap();
        }
    }
    wtr.flush().unwrap();
    eprintln!("finished {} jobs in {:.1}s", jobs.len(), start.elapsed().as_secs_f64());
}
