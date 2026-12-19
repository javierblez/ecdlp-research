use std::env;
use std::sync::Mutex;
use std::thread;
const M: u64 = (1u64 << 61) - 1;
const HALF: u64 = M / 2;
const PHI: u64 = 11400714819323198485u64; // 2^64 / golden ratio
const CAP: u64 = 163840;
#[inline(always)] fn mix64(mut z: u64) -> u64 {
z = z.wrapping_add(0x9e3779b97f4a7c15);
z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
z ^ (z >> 31)
}
#[inline(always)] fn xnext(s: &mut u64) -> u64 {
let mut x = *s;
x ^= x << 13; x ^= x >> 7; x ^= x << 17; *s = x; x
}
fn sha256_u128(seed: u64, ctr: u64) -> [u8; 32] {
const K: [u32; 64] = [
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
let mut h: [u32; 8] = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
let mut w = [0u32; 64];
w[0] = seed as u32; w[1] = (seed >> 32) as u32; w[2] = ctr as u32; w[3] = (ctr >> 32) as u32;
w[4] = 0x80000000;
for i in 5..15 { w[i] = 0; }
w[15] = 128; // 16 bytes * 8 bits
for i in 16..64 {
let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
}
let (mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut hh) = (h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]);
for i in 0..64 {
let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
let ch = (e & f) ^ ((!e) & g);
let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
let maj = (a & b) ^ (a & c) ^ (b & c);
let t2 = s0.wrapping_add(maj);
hh = g; g = f; f = e; e = d.wrapping_add(t1); d = c; c = b; b = a; a = t1.wrapping_add(t2);
}
h[0]=h[0].wrapping_add(a); h[1]=h[1].wrapping_add(b); h[2]=h[2].wrapping_add(c); h[3]=h[3].wrapping_add(d);
h[4]=h[4].wrapping_add(e); h[5]=h[5].wrapping_add(f); h[6]=h[6].wrapping_add(g); h[7]=h[7].wrapping_add(hh);
let mut out = [0u8; 32];
for i in 0..8 { out[i*4..i*4+4].copy_from_slice(&h[i].to_be_bytes()); }
out
}
#[inline(always)] fn fold(v: u64, omode: u8) -> u64 {
let lo = if v > HALF { M - v } else { v };
if lo == 0 { return 0; }
let bit = if omode == 0 { mix64(lo) >> 63 } else { (lo.wrapping_mul(PHI)) >> 63 };
if bit == 0 { lo } else { M - lo }
}
#[inline(always)] fn jidx(c: u64, imode: u8, mask: u64, logj: u32) -> usize {
if imode == 0 { (mix64(c) & mask) as usize } else { (c.wrapping_mul(PHI) >> (64 - logj)) as usize }
}
#[inline(always)] fn make_table(variant: u32, table: u64, j: usize, imode: u8, omode: u8, tmode: u8) -> [u64; 64] {
let mut tab = [0u64; 64];
let seed = mix64(0x1234abcd5678ef01u64 ^ ((variant as u64) << 56) ^ (table.wrapping_mul(PHI)));
for i in 0..j {
let r = if tmode == 0 {
mix64(seed ^ ((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15))) % (M - 1)
} else {
let h = sha256_u128(seed, i as u64);
u64::from_le_bytes([h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]]) % (M - 1)
};
tab[i] = r + 1;
}
let _ = (imode, omode);
tab
}
fn run_table(variant: u32, table: u64, j: usize, steps: u64, imode: u8, omode: u8, tmode: u8) -> (u64, [u64;8], [u64;8], [u64;17]) {
let tab = make_table(variant, table, j, imode, omode, tmode);
let mask = (j as u64) - 1;
let logj = (j as u64).trailing_zeros();
let mut rng = mix64(0xabcdef0123456789u64 ^ (variant as u64).wrapping_mul(0x1111111111111111) ^ table.wrapping_mul(0x9e3779b97f4a7c15));
let mut c = fold(xnext(&mut rng) % M, omode);
let mut hist = [0u64; 16];
let mut hlen = 0usize;
let mut age: u64 = 0;
let mut elig = [0u64; 8];
let mut ev = [0u64; 8];
let mut diag = [0u64; 17];
let mut total: u64 = 0;
while total < steps {
total += 1;
for k in 1..=8usize { if hlen >= 2 * k { elig[k-1] += 1; } }
let mut lag = 0usize;
for l in 0..hlen { if hist[l] == c { lag = l + 1; break; } }
if lag > 0 {
diag[lag] += 1;
if lag % 2 == 0 && lag <= 16 { ev[lag/2 - 1] += 1; }
c = fold(xnext(&mut rng) % M, omode);
hlen = 0;
age = 0;
continue;
}
if (c & 4095) == 0 {
diag[0] += 1; c = fold(xnext(&mut rng) % M, omode); hlen = 0; age = 0; continue;
} else if age >= CAP {
diag[16] += 1; c = fold(xnext(&mut rng) % M, omode); hlen = 0; age = 0; continue;
}
let old = c;
let idx = jidx(old, imode, mask, logj);
let mut v = old.wrapping_add(tab[idx]);
if v >= M { v -= M; }
c = fold(v, omode);
if hlen < 16 {
let mut i = hlen;
while i > 0 { hist[i] = hist[i - 1]; i -= 1; }
hist[0] = old; hlen += 1;
} else {
let mut i = 15;
while i > 0 { hist[i] = hist[i - 1]; i -= 1; }
hist[0] = old;
}
age += 1;
}
(total, elig, ev, diag)
}
fn main() {
let args: Vec<String> = env::args().collect();
let mode = args.get(1).map(|s| s.as_str()).unwrap_or("smoke");
let steps: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5_000_000);
let tables: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(20);
let vars_arg = args.get(4).map(|s| s.as_str()).unwrap_or("0,1,2,3");
let js: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(32);
let combos: [(u8,u8,u8); 8] = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)];
let vids: Vec<u32> = vars_arg.split(',').map(|x| x.parse().unwrap()).collect();
if mode == "sha" {
let h = sha256_u128(0, 0);
for b in h { print!("{:02x}", b); }
println!();
return;
}
if mode == "smoke" {
let t0 = std::time::Instant::now();
for &vi in &vids {
let (im, om, tm) = combos[vi as usize];
let (tot, elig, ev, diag) = run_table(vi, 0, js, steps, im, om, tm);
let jf = js as f64;
print!("V{} ({}{}{}) steps={} ", vi, im, om, tm, tot);
for k in 5..=7 {
let ck = 2.0 * jf.powi(k as i32) * ev[k-1] as f64 / elig[k-1].max(1) as f64;
print!("k{} ev={} elig={} ck={:.2} ", k, ev[k-1], elig[k-1], ck);
}
println!("dp={} cap={} lags={:?} elapsed={:.2}s", diag[0], diag[16], &diag[1..=8], t0.elapsed().as_secs_f64());
}
return;
}
let t0 = std::time::Instant::now();
let results: Mutex<Vec<(u32,u64,u64,[u64;8],[u64;8],[u64;17])>> = Mutex::new(Vec::new());
thread::scope(|scope| {
let mut handles = Vec::new();
for &vi in &vids {
let (im, om, tm) = combos[vi as usize];
for t in 0..tables {
let res = &results;
handles.push(scope.spawn(move || {
let (tot, elig, ev, diag) = run_table(vi, t, js, steps, im, om, tm);
res.lock().unwrap().push((vi, t, tot, elig, ev, diag));
}));
}
}
for h in handles { h.join().unwrap(); }
});
let mut out = results.into_inner().unwrap();
out.sort_by_key(|x| (x.0, x.1));
println!("# elapsed_s={:.2} steps_per_table={} tables={} J={}", t0.elapsed().as_secs_f64(), steps, tables, js);
println!("variant\ttable\tsteps\telig5\tev5\telig6\tev6\telig7\tev7");
for (vi,t,tot,el,ev,_diag) in out {
println!("V{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", vi, t, tot, el[4], ev[4], el[5], ev[5], el[6], ev[6]);
}
}
