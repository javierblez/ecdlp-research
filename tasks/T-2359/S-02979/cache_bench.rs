// Calibrate L1d/L2/L3 pointer-chase latency on P-core 0, solo vs with an L3-occupying competitor on sibling P-cores.
use std::env;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

fn make_cycle(n_lines: usize, seed: u64) -> Vec<usize> {
    // Sattolo random single-cycle permutation over cache-line indices (stride 64B = 8 usize)
    let mut perm: Vec<usize> = (0..n_lines).collect();
    let mut s = seed;
    for i in (1..n_lines).rev() {
        s = s.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        let j = (z as usize) % i;
        perm.swap(i, j);
    }
    let mut buf = vec![0usize; n_lines * 8];
    for i in 0..n_lines {
        buf[i * 8] = perm[i] * 8;
    }
    buf
}

fn measure_latency_ns(bytes: usize, iters: usize) -> f64 {
    let n_lines = (bytes / 64).max(16);
    let buf = make_cycle(n_lines, 0x123456789abcdef0 ^ (bytes as u64));
    // Warmup
    let mut idx = 0usize;
    for _ in 0..(n_lines * 2).min(500_000) {
        idx = unsafe { *buf.get_unchecked(idx) };
    }
    let t0 = Instant::now();
    for _ in 0..iters {
        idx = unsafe { *buf.get_unchecked(idx) };
    }
    let dt = t0.elapsed().as_secs_f64();
    std::hint::black_box(idx);
    dt * 1e9 / (iters as f64)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "hog" {
        // L3 competitor mode: args = hog <total_mb> <n_threads>
        let total_mb: usize = args[2].parse().unwrap();
        let n_threads: usize = args[3].parse().unwrap();
        let per_bytes = (total_mb * 1024 * 1024) / n_threads;
        let stop = Arc::new(AtomicBool::new(false));
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let stop = Arc::clone(&stop);
            handles.push(thread::spawn(move || {
                // Allocate per_bytes and stream random 64B cache-line touches continuously
                let n_lines = per_bytes / 64;
                let mut buf = vec![0u64; n_lines * 8];
                let mut idx = (t * 997) % n_lines;
                let stride = 104729 % n_lines.max(2) | 1;
                let mut acc = 1u64;
                while !stop.load(Ordering::Relaxed) {
                    for _ in 0..16384 {
                        idx += stride;
                        if idx >= n_lines { idx -= n_lines; }
                        let v = unsafe { *buf.get_unchecked(idx * 8) };
                        acc = acc.wrapping_add(v).wrapping_add(1);
                        unsafe { *buf.get_unchecked_mut(idx * 8) = acc; }
                    }
                }
                std::hint::black_box(acc);
            }));
        }
        for h in handles { h.join().unwrap(); }
        return;
    }

    let sizes_kb = [16, 32, 64, 128, 256, 512, 1024, 1536, 2048, 4096, 6144, 8192, 12288, 16384, 24576, 32768, 49152, 65536];
    for &kb in &sizes_kb {
        let iters = if kb <= 4096 { 4_000_000 } else { 1_500_000 };
        let ns = measure_latency_ns(kb * 1024, iters);
        println!("{:6} KiB ({:5.2} MiB): {:6.2} ns/access", kb, kb as f64 / 1024.0, ns);
    }
}
