// T-1886 exact certificate search: find t forms covering >= |W|-1 weight-w secrets.
// Coordinates P_i=(b_i,c_i) in F_r^2; pair n_ij=(c_j-c_i)/(b_j-b_i) mod r.
// Normalize P0=(0,0), P1=(1,s0), s0 in W (translation+scaling symmetry).
// Prefix of t-1 points is built "perfect" (all pair slopes in W and distinct); the last
// point is then searched over all ordered pairs of slopes in W to P0,P1.
use std::env;
use std::time::Instant;

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    let mut d = 2u64;
    while d * d <= n { if n % d == 0 { return false; } d += 1; }
    true
}
fn next_prime(mut n: u64) -> u64 { while !is_prime(n) { n += 1; } n }

struct Ctx {
    r: u32, rb: u32, n: usize, t: usize, w: u32,
    vals: Vec<u32>, idx: Vec<i32>, inv: Vec<u32>,
    pts: Vec<(u32, u32)>, best_new: usize, best_pts: Option<Vec<(u32,u32)>>,
    nodes: u64, found: bool, need: usize, sol_count: u64,
    start: Instant, time_limit: f64, aborted: bool,
}

fn check_final(ctx: &mut Ctx, used: u128, s0: u32, prefix_len: usize) {
    let n = ctx.n as u32;
    for i1 in 0..n {
        let n1 = ctx.vals[i1 as usize] as u64;
        for i2 in 0..n {
            if i1 == i2 { continue; }
            let n2 = ctx.vals[i2 as usize] as u64;
            let s0u = s0 as u64;
            let num = (s0u + ctx.r as u64 - n2) % ctx.r as u64;
            let den = ((n1 + ctx.r as u64 - n2) % ctx.r as u64) as usize;
            if den == 0 { continue; }
            let b = (num * ctx.inv[den] as u64 % ctx.r as u64) as u32;
            if b == 0 || b == 1 { continue; }
            let c = (n1 * b as u64 % ctx.r as u64) as u32;
            // evaluate edges to prefix points 0..prefix_len-1; P0 edge=n1, P1 edge=n2 already
            let mut newmask: u128 = 0;
            for k in 2..prefix_len {
                let (bk, ck) = ctx.pts[k];
                if b == bk { continue; } // vertical edge -> waste
                let db = ((b + ctx.r - bk) % ctx.r) as usize;
                let dc = ((c + ctx.r - ck) % ctx.r) as u64;
                let val = (dc * ctx.inv[db] as u64 % ctx.r as u64) as u32;
                if val < ctx.rb {
                    let wi = ctx.idx[val as usize];
                    if wi >= 0 {
                        let bit = 1u128 << (wi as u32);
                        if (used & bit) == 0 { newmask |= bit; }
                    }
                }
            }
            // also account edges to P0,P1 if their values weren't in used (n1,n2)
            for &v in &[n1 as u32, n2 as u32] {
                if v < ctx.rb { let wi = ctx.idx[v as usize]; if wi >= 0 { let bit = 1u128 << (wi as u32); if (used & bit) == 0 { newmask |= bit; } } }
            }
            let total = (used | newmask).count_ones() as usize;
            let newc = newmask.count_ones() as usize;
            if newc > ctx.best_new { ctx.best_new = newc; }
            if total >= ctx.need {
                ctx.sol_count += 1;
                if ctx.found { return; }
                let mut pp = ctx.pts[..prefix_len].to_vec();
                pp.push((b, c));
                ctx.best_pts = Some(pp);
                ctx.found = true;
                return;
            }
        }
    }
}

fn dfs(ctx: &mut Ctx, d: usize, used: u128, s0: u32, prefix_len: usize, node_limit: u64) {
    if ctx.found || ctx.aborted || ctx.nodes > node_limit { return; }
    ctx.nodes += 1;
    if (ctx.nodes & 0x3FFF) == 0 && ctx.start.elapsed().as_secs_f64() > ctx.time_limit { ctx.aborted = true; return; }
    if d == prefix_len {
        check_final(ctx, used, s0, prefix_len);
        return;
    }
    let n = ctx.n;
    let rr = ctx.r as u64;
    let vals = ctx.vals.clone();
    for i1 in 0..n {
        if (used >> i1) & 1 != 0 { continue; }
        let n1 = vals[i1] as u64;
        for i2 in 0..n {
            if i2 == i1 || (used >> i2) & 1 != 0 { continue; }
            let n2 = vals[i2] as u64;
            let num = (s0 as u64 + rr - n2) % rr;
            let den = ((n1 + rr - n2) % rr) as usize;
            if den == 0 { continue; }
            let b = (num * ctx.inv[den] as u64 % rr) as u32;
            if b == 0 || b == 1 { continue; }
            let c = (n1 * b as u64 % rr) as u32;
            let mut newmask: u128 = (1u128 << i1) | (1u128 << i2);
            let mut ok = true;
            for k in 2..d {
                let (bk, ck) = ctx.pts[k];
                if b == bk { ok = false; break; }
                let db = ((b + ctx.r - bk) % ctx.r) as usize;
                let dc = ((c + ctx.r - ck) % ctx.r) as u64;
                let val = (dc * ctx.inv[db] as u64 % rr) as u32;
                if val >= ctx.rb { ok = false; break; }
                let wi = ctx.idx[val as usize];
                if wi < 0 { ok = false; break; }
                let bit = 1u128 << (wi as u32);
                if ((used | newmask) & bit) != 0 { ok = false; break; }
                newmask |= bit;
            }
            if !ok { continue; }
            ctx.pts[d] = (b, c);
            dfs(ctx, d + 1, used | newmask, s0, prefix_len, node_limit);
            if ctx.found || ctx.aborted || ctx.nodes > node_limit { return; }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let b: u32 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(6);
    let w: u32 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3);
    let t: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(7);
    let node_limit: u64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(50_000_000);
    let time_limit: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(15.0);
    let rb: u32 = 1u32 << b;
    let r: u32 = next_prime(rb as u64 + 1) as u32;
    let mut vals = Vec::new();
    for x in 0..rb { if x.count_ones() == w { vals.push(x); } }
    let n = vals.len();
    let need = if n >= 2 { n - 1 } else { 0 };
    let e = t * (t - 1) / 2;
    println!("b={} w={} N={} r={} t={} pairs={} need={} slack={}", b, w, n, r, t, e, need, e as i64 - need as i64);
    if t < 2 || e < need { println!("INFEASIBLE_BY_PAIR_BOUND"); return; }
    if t == 2 {
        if need <= 1 { println!("FOUND pts=[(0,0),(1,{})] covered={}", vals[0], if need==1 {1} else {0}); } else { println!("INFEASIBLE"); }
        return;
    }
    let mut idx = vec![-1i32; rb as usize];
    for (i, &v) in vals.iter().enumerate() { idx[v as usize] = i as i32; }
    let mut inv = vec![0u32; r as usize];
    inv[1] = 1;
    for i in 2..r as usize { inv[i] = (r - (r as u64 / i as u64 * inv[(r as usize) % i] as u64 % r as u64) as u32) % r; }
    let prefix_len = t - 1;
    let t0 = Instant::now();
    let mut total_nodes = 0u64; let mut any = false; let mut sol_total = 0u64; let mut best_overall = 0usize;
    let mut sol_pts: Option<Vec<(u32,u32)>> = None; let mut aborted = false;
    for &s0 in &vals {
        let mut ctx = Ctx { r, rb, n, t, w, vals: vals.clone(), idx: idx.clone(), inv: inv.clone(),
            pts: vec![(0,0); t], best_new: 0, best_pts: None, nodes: 0, found: false, need, sol_count: 0,
            start: t0, time_limit, aborted: false };
        ctx.pts[0] = (0, 0); ctx.pts[1] = (1, s0);
        let used = 1u128 << vals.iter().position(|&v| v == s0).unwrap();
        if prefix_len <= 2 { check_final(&mut ctx, used, s0, prefix_len); }
        else { dfs(&mut ctx, 2, used, s0, prefix_len, node_limit); }
        total_nodes += ctx.nodes;
        if ctx.best_new > best_overall { best_overall = ctx.best_new; }
        if ctx.found { any = true; sol_total += ctx.sol_count; if sol_pts.is_none() { sol_pts = ctx.best_pts.clone(); } }
        if any { break; }
        if ctx.aborted || t0.elapsed().as_secs_f64() > time_limit { aborted = true; break; }
    }
    let dt = t0.elapsed().as_secs_f64();
    println!("nodes={} time={:.2}s any_found={} best_new_edges={} sol_count_seen={} node_limit_hit={} aborted={}", total_nodes, dt, any, best_overall, sol_total, total_nodes > node_limit, aborted);
    if let Some(pp) = sol_pts {
        // verify coverage
        let mut cov = std::collections::BTreeSet::new();
        for i in 0..pp.len() { for j in i+1..pp.len() {
            let (bi, ci) = pp[i]; let (bj, cj) = pp[j];
            if bi == bj { continue; }
            let db = ((bj + r - bi) % r) as usize;
            let dc = ((cj + r - ci) % r) as u64;
            let val = (dc * inv[db] as u64 % r as u64) as u32;
            if val < rb && idx[val as usize] >= 0 { cov.insert(val); }
        }}
        println!("CERT pts={:?}", pp);
        println!("covered={} values={:?}", cov.len(), cov.iter().collect::<Vec<_>>());
    }
}
