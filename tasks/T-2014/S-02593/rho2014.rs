// T-2014 fresh negation-map rho engine (no external crates). Written from scratch.
// A=2, W=64 lock-step walkers with batch inversion, DB=10, m in {1,4,16} targets with weighted
// union-find relation solving and tame/wild walkers, J in {64,1024}, lag 2..4 repeat escape
// (arm 0 random-different, arm 1 index+1), trail cap 20*2^DB per walker with cap restarts counted,
// session cap floor(80*sqrt(r)*sqrt(m))+1000. Logs per session: adds, actual stored DP hits,
// table entries (distinct insertions), open walkers at relation close, cap restarts, escapes,
// censored, ok, recovered scalars; planted scalars logged per session.
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::Instant;

const W: usize = 64;
const DB: u32 = 10;
const TS: usize = 1 << 19;
const TSMASK: usize = TS - 1;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}
struct Rng { s: u64 }
impl Rng {
    fn new(seed: u64) -> Rng { Rng { s: seed } }
    #[inline(always)]
    fn next(&mut self) -> u64 { self.s = self.s.wrapping_add(0x9E3779B97F4A7C15); mix64(self.s) }
}
#[inline(always)]
fn mulm(a: u64, b: u64, m: u64) -> u64 { ((a as u128 * b as u128) % (m as u128)) as u64 }
#[inline(always)]
fn addm(a: u64, b: u64, m: u64) -> u64 { let s = a + b; if s >= m { s - m } else { s } }
#[inline(always)]
fn subm(a: u64, b: u64, m: u64) -> u64 { if a >= b { a - b } else { a + m - b } }
fn powm(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 { if e & 1 == 1 { r = mulm(r, a, m); } a = mulm(a, a, m); e >>= 1; }
    r
}
#[inline(always)]
fn invm(a: u64, m: u64) -> u64 { powm(a, m - 2, m) }
#[inline(always)]
fn sgn(s: i8, v: u64, r: u64) -> u64 { if s > 0 { v } else if v == 0 { 0 } else { r - v } }

#[derive(Clone, Copy)]
struct Curve { r: u64, p: u64, px: u64, py: u64 }

fn eadd(p1: Option<(u64, u64)>, p2: Option<(u64, u64)>, p: u64) -> Option<(u64, u64)> {
    match (p1, p2) {
        (None, q) => q,
        (q, None) => q,
        (Some((x1, y1)), Some((x2, y2))) => {
            let lam;
            if x1 == x2 {
                if addm(y1, y2, p) == 0 { return None; }
                lam = mulm(mulm(3, mulm(x1, x1, p), p), invm(addm(y1, y1, p), p), p);
            } else {
                lam = mulm(subm(y2, y1, p), invm(subm(x2, x1, p), p), p);
            }
            let x3 = subm(subm(mulm(lam, lam, p), x1, p), x2, p);
            let y3 = subm(mulm(subm(x1, x3, p), lam, p), y1, p);
            Some((x3, y3))
        }
    }
}
fn emul(mut k: u64, pt: (u64, u64), p: u64) -> Option<(u64, u64)> {
    let mut r: Option<(u64, u64)> = None;
    let mut a = Some(pt);
    while k > 0 {
        if k & 1 == 1 { r = eadd(r, a, p); }
        k >>= 1;
        if k > 0 { a = eadd(a, a, p); }
    }
    r
}

struct DpTab { tx: Vec<u64>, tc: Vec<u64>, te: Vec<i8>, tid: Vec<u8>, stamp: Vec<u32>, gen: u32 }
impl DpTab {
    fn new() -> DpTab {
        DpTab { tx: vec![0; TS], tc: vec![0; TS], te: vec![0; TS], tid: vec![0; TS], stamp: vec![0; TS], gen: 0 }
    }
}
struct Row {
    cidx: usize, bits: u32, j: usize, m: usize, esc: u8, s: usize, seed: u64,
    adds: u64, dps: u64, entries: u64, openw: u64, capres: u64, nesc: u64, cens: u8, ok: u8,
    rec: Vec<u64>, planted: Vec<u64>, badrel: u64,
}
struct Wk { x: u64, y: u64, c: u64, e: i8, id: usize, steps: u64, hp: usize, ring: [u64; 8], esc: bool }

fn find(par: &[usize; 17], sg: &[i8; 17], pt: &[u64; 17], v0: usize, r: u64) -> (usize, i8, u64) {
    let mut cur = v0; let mut s: i8 = 1; let mut acc: u64 = 0;
    while par[cur] != cur {
        acc = addm(sgn(s, pt[cur], r), acc, r);
        s *= sg[cur];
        cur = par[cur];
    }
    (cur, s, acc)
}

fn relate(par: &mut [usize; 17], sg: &mut [i8; 17], pt: &mut [u64; 17], known: &mut [bool; 17], val: &mut [u64; 17],
          badrel: &mut u64, u: usize, v: usize, eps: i8, d: u64, r: u64) {
    let (ru, su, pu) = find(par, sg, pt, u, r);
    let (rv, sv, pv) = find(par, sg, pt, v, r);
    if ru == rv {
        let lhs = (su as i64) - (eps as i64) * (sv as i64);
        let rhs = subm(addm(sgn(eps, pv, r), d, r), pu, r);
        if lhs == 0 {
            if rhs != 0 { *badrel += 1; }
        } else {
            let inv2 = (r + 1) / 2;
            let nru = if lhs == 2 { mulm(rhs, inv2, r) } else if rhs == 0 { 0 } else { mulm(r - rhs, inv2, r) };
            if known[ru] { if val[ru] != nru { *badrel += 1; } } else { known[ru] = true; val[ru] = nru; }
        }
        return;
    }
    let ns = su * eps * sv;
    let t = subm(addm(sgn(eps, pv, r), d, r), pu, r);
    let np = sgn(su, t, r);
    par[ru] = rv; sg[ru] = ns; pt[ru] = np;
    if known[ru] && !known[rv] {
        val[rv] = sgn(ns, subm(val[ru], np, r), r);
        known[rv] = true;
    } else if known[ru] && known[rv] {
        if addm(sgn(ns, val[rv], r), np, r) != val[ru] { *badrel += 1; }
    }
}

fn reseed(w: &mut Wk, rrng: &mut Rng, planted: &[u64], pbig: (u64, u64), p: u64, r: u64, halfp: u64) {
    let c0 = 1 + rrng.next() % (r - 1);
    let mut e: i8 = 1;
    let mut c = c0;
    let base = emul(c0, pbig, p).unwrap();
    let pt = if w.id < planted.len() { eadd(Some(base), Some(emul(planted[w.id], pbig, p).unwrap()), p).unwrap() } else { base };
    let (mut x, mut y) = pt;
    if y > halfp { y = p - y; c = if c == 0 { 0 } else { r - c }; e = -e; }
    w.x = x; w.y = y; w.c = c; w.e = e; w.steps = 0; w.hp = 0; w.ring = [0; 8]; w.esc = false;
}

fn run_session(cv: &Curve, dp: &mut DpTab, jmax: usize, m: usize, esc: u8, sess: usize, seed: u64, nt: usize) -> Row {
    let r = cv.r; let p = cv.p; let halfp = (p - 1) / 2; let pbig = (cv.px, cv.py);
    let mut rng = Rng::new(seed);
    let mut planted = vec![0u64; m];
    for q in 0..m { planted[q] = 1 + rng.next() % (r - 1); }
    let mut sa = vec![0u64; jmax];
    let mut sx = vec![0u64; jmax];
    let mut sy = vec![0u64; jmax];
    for j in 0..jmax {
        sa[j] = 1 + rng.next() % (r - 1);
        let q = emul(sa[j], pbig, p).unwrap();
        sx[j] = q.0; sy[j] = q.1;
    }
    let mut rrng = Rng::new(mix64(seed ^ 0xA5A5A5A5A5A5A5A5));
    let mut erng = Rng::new(mix64(seed ^ 0xE5CA9E5CA9E5CA9E));
    let cap = (20u64) << DB;
    let capadds = ((80.0 * (r as f64).sqrt() * (m as f64).sqrt()).floor() as u64) + 1000;
    let mask = (1u64 << DB) - 1;
    let mut wks: Vec<Wk> = Vec::with_capacity(W);
    for i in 0..W {
        let id = if i < nt { m } else { (i - nt) % m };
        let c0 = 1 + rng.next() % (r - 1);
        let mut e: i8 = 1;
        let mut c = c0;
        let base = emul(c0, pbig, p).unwrap();
        let pt = if id < m { eadd(Some(base), Some(emul(planted[id], pbig, p).unwrap()), p).unwrap() } else { base };
        let (mut x, mut y) = pt;
        if y > halfp { y = p - y; c = if c == 0 { 0 } else { r - c }; e = -e; }
        wks.push(Wk { x, y, c, e, id, steps: 0, hp: 0, ring: [0; 8], esc: false });
    }
    let mut par = [0usize; 17]; let mut sg = [1i8; 17]; let mut pt_ = [0u64; 17];
    let mut known = [false; 17]; let mut val = [0u64; 17];
    for q in 0..=m { par[q] = q; sg[q] = 1; pt_[q] = 0; known[q] = false; val[q] = 0; }
    known[m] = true; val[m] = 0;
    let mut badrel: u64 = 0;
    dp.gen = dp.gen.wrapping_add(1);
    if dp.gen == 0 { for v in dp.stamp.iter_mut() { *v = 0; } dp.gen = 1; }
    let gen = dp.gen;
    let mut adds: u64 = 0; let mut dps: u64 = 0; let mut entries: u64 = 0;
    let mut capres: u64 = 0; let mut nesc: u64 = 0;
    let mut done = false; let mut censored = false;
    let mut jj = [0usize; W]; let mut spec = [false; W]; let mut dbl = [false; W];
    let mut den = [1u64; W]; let mut pre = [1u64; W + 1]; let mut invd = [1u64; W];
    while !done {
        for i in 0..W {
            let w = &mut wks[i];
            let mut j = (mix64(w.x) & ((jmax - 1) as u64)) as usize;
            if w.esc {
                if esc == 1 { j = (j + 1) % jmax; }
                else { j = (j + 1 + (erng.next() % ((jmax - 1) as u64)) as usize) % jmax; }
                w.esc = false;
            }
            jj[i] = j;
            if w.x == sx[j] { spec[i] = true; dbl[i] = w.y == sy[j]; den[i] = 1; }
            else { spec[i] = false; dbl[i] = false; den[i] = subm(sx[j], w.x, p); }
        }
        pre[0] = 1;
        for i in 0..W { pre[i + 1] = mulm(pre[i], den[i], p); }
        let mut acc = invm(pre[W], p);
        for i in (0..W).rev() { invd[i] = mulm(acc, pre[i], p); acc = mulm(acc, den[i], p); }
        for i in 0..W {
            if done { break; }
            adds += 1;
            if adds > capadds { censored = true; done = true; break; }
            let j = jj[i];
            let (xj, yj) = (sx[j], sy[j]);
            let x3; let mut y3; let mut cnew; let mut enew;
            {
                let w = &mut wks[i];
                if spec[i] {
                    if dbl[i] {
                        let lam = mulm(mulm(3, mulm(w.x, w.x, p), p), invm(addm(w.y, w.y, p), p), p);
                        x3 = subm(subm(mulm(lam, lam, p), w.x, p), w.x, p);
                        y3 = subm(mulm(subm(w.x, x3, p), lam, p), w.y, p);
                        cnew = addm(addm(w.c, w.c, r), sa[j], r);
                        enew = w.e;
                    } else {
                        reseed(w, &mut rrng, &planted, pbig, p, r, halfp);
                        capres += 1;
                        continue;
                    }
                } else {
                    let lam = mulm(subm(yj, w.y, p), invd[i], p);
                    x3 = subm(subm(mulm(lam, lam, p), w.x, p), xj, p);
                    y3 = subm(mulm(subm(w.x, x3, p), lam, p), w.y, p);
                    cnew = addm(w.c, sa[j], r);
                    enew = w.e;
                }
                if y3 > halfp { y3 = p - y3; cnew = if cnew == 0 { 0 } else { r - cnew }; enew = -enew; }
                let mut isrep = false;
                for g in 2..=4usize {
                    let idx = (w.hp + 8 - (g - 1)) & 7;
                    if w.ring[idx] == x3 { isrep = true; break; }
                }
                if isrep { nesc += 1; w.esc = true; }
                w.hp = (w.hp + 1) & 7; w.ring[w.hp] = x3;
                w.steps += 1;
                w.x = x3; w.y = y3; w.c = cnew; w.e = enew;
            }
            if (x3 & mask) == 0 {
                dps += 1;
                wks[i].steps = 0;
                let w_id = wks[i].id;
                let mut t = ((x3.wrapping_mul(0xD6E8FEB86659FD93)) >> 32) as usize & TSMASK;
                loop {
                    if dp.stamp[t] != gen {
                        dp.stamp[t] = gen; dp.tx[t] = x3; dp.tc[t] = cnew; dp.te[t] = enew; dp.tid[t] = w_id as u8;
                        entries += 1;
                        break;
                    }
                    if dp.tx[t] == x3 {
                        let u = dp.tid[t] as usize; let c1 = dp.tc[t]; let e1 = dp.te[t];
                        let v = w_id;
                        if !(u == m && v == m) {
                            let e1s: i8 = if u == m { 1 } else { e1 };
                            let e2s: i8 = if v == m { 1 } else { enew };
                            if !(u == v && e1s == e2s) {
                                let eps = e1s * e2s;
                                let d = sgn(e1s, subm(cnew, c1, r), r);
                                relate(&mut par, &mut sg, &mut pt_, &mut known, &mut val, &mut badrel, u, v, eps, d, r);
                                let mut all = true;
                                for q in 0..m { let (rt, _, _) = find(&par, &sg, &pt_, q, r); if !known[rt] { all = false; break; } }
                                if all { done = true; }
                            }
                        }
                        break;
                    }
                    t = (t + 1) & TSMASK;
                }
            } else if wks[i].steps > cap {
                let w = &mut wks[i];
                reseed(w, &mut rrng, &planted, pbig, p, r, halfp);
                capres += 1;
            }
        }
    }
    let openw = wks.iter().filter(|w| w.steps > 0).count() as u64;
    if esc == 1 && sess == 0 && env::var("DBG2014").is_ok() {
        let rs: u64 = wks.iter().map(|w| w.steps).sum();
        eprintln!("DBG J={} m={} adds={} dps={} entries={} resid={} eg={} openw={}", jmax, m, adds, dps, entries, rs, adds as i64 - (1i64 << DB) * dps as i64, openw);
    }
    let mut rec = vec![0u64; m];
    let mut ok: u8 = if censored { 0 } else { 1 };
    if !censored {
        for q in 0..m {
            let (rt, s, po) = find(&par, &sg, &pt_, q, r);
            if known[rt] { rec[q] = addm(sgn(s, val[rt], r), po, r); if rec[q] != planted[q] { ok = 0; } } else { ok = 0; }
        }
    }
    let bits = 64 - cv.r.leading_zeros();
    Row { cidx: 0, bits, j: jmax, m, esc, s: sess, seed, adds, dps, entries, openw, capres, nesc, cens: if censored { 1 } else { 0 }, ok, rec, planted, badrel }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let curves_path = args.get(1).cloned().unwrap_or("curves2014.txt".to_string());
    let out_path = args.get(2).cloned().unwrap_or("runs2014.txt".to_string());
    let threads: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(16);
    let pairs: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(150);
    let mut curves = Vec::new();
    for line in BufReader::new(File::open(&curves_path).expect("curves")).lines() {
        let l = line.unwrap();
        let t: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        if t.len() == 6 { curves.push((t[0] as usize, Curve { r: t[1], p: t[2], px: t[4], py: t[5] })); }
    }
    let curves = Arc::new(curves);
    let js = [64usize, 1024usize];
    let ms = [1usize, 4, 16];
    let mut tasks = Vec::new();
    for &j in &js {
        for &m in &ms {
            for s in 0..pairs {
                let cidx = s % curves.len();
                let seed = mix64(0x5432303134000000u64 ^ ((j as u64) << 40) ^ ((m as u64) << 32) ^ (s as u64) ^ 0x9E3779B97F4A7C15);
                for esc in 0..2u8 { tasks.push((j, m, s, esc, cidx, seed)); }
            }
        }
    }
    let total = tasks.len();
    let tasks = Arc::new(tasks);
    let next = Arc::new(AtomicUsize::new(0));
    let (tx, rx) = mpsc::channel::<(usize, usize, usize, usize, usize, Row)>();
    let t0 = Instant::now();
    let mut handles = Vec::new();
    for _ in 0..threads {
        let tasks = Arc::clone(&tasks); let next = Arc::clone(&next); let curves = Arc::clone(&curves); let tx = tx.clone();
        handles.push(thread::spawn(move || {
            let mut dp = DpTab::new();
            loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= tasks.len() { break; }
                let (j, m, s, esc, cidx, seed) = tasks[idx];
                let nt = {
                    let v = ((W as f64) / (1.0 + (m as f64).sqrt()) + 0.5).floor() as usize;
                    if v < 1 { 1 } else if v > W - 1 { W - 1 } else { v }
                };
                let r = run_session(&curves[cidx].1, &mut dp, j, m, esc, s, seed, nt);
                tx.send((j, m, s, esc as usize, cidx, r)).unwrap();
            }
        }));
    }
    drop(tx);
    let mut rows: Vec<(usize, usize, usize, u8, usize, Row)> = Vec::new();
    for (j, m, s, esc, cidx, r) in rx { rows.push((j, m, s, esc as u8, cidx, r)); }
    let _ = total;
    for h in handles { h.join().unwrap(); }
    rows.sort_by_key(|x| (x.0, x.1, x.2, x.3));
    let f = File::create(&out_path).unwrap();
    let mut w = BufWriter::new(f);
    for (idx, cv) in curves.iter() { writeln!(w, "#c {} {} {} 1 {} {}", idx, cv.r, cv.p, cv.px, cv.py).unwrap(); }
    for (j, m, s, esc, cidx, r) in rows.iter() {
        let _ = (j, m, s, esc, cidx);
        if *esc == 1 {
            write!(w, "#p {} {} {} {} {}", j, m, s, r.seed, r.planted.len()).unwrap();
            for v in r.planted.iter() { write!(w, " {}", v).unwrap(); }
            writeln!(w).unwrap();
        }
    }
    for (j, m, s, esc, cidx, r) in rows.iter() {
        write!(w, "R {} {} {} {} {} {} {}", cidx, r.bits, j, m, esc, s, r.seed).unwrap();
        write!(w, " {} {} {} {} {} {} {} {} {}", r.adds, r.dps, r.entries, r.openw, r.capres, r.nesc, r.cens, r.ok, r.badrel).unwrap();
        for v in r.rec.iter() { write!(w, " {}", v).unwrap(); }
        writeln!(w).unwrap();
    }
    let verified = rows.iter().filter(|x| x.5.ok == 1).count();
    let cens = rows.iter().filter(|x| x.5.cens == 1).count();
    let badrel: u64 = rows.iter().map(|x| x.5.badrel).sum();
    eprintln!("DONE runs={} verified={} censored={} badrel={} elapsed={:.2}s threads={}", total, verified, cens, badrel, t0.elapsed().as_secs_f64(), threads);
}
