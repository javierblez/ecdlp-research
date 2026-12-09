#!/usr/bin/env python3
"""
T-0472: Bleichenbacher Range-Reduction and FFT Bias Amplification vs BKZ-beta
and Pollard rho/Kangaroo for ell in {1, 2}-bit HNP-ECDLP on I-002, I-003, I-004.

Deterministic, stdlib-only Python 3.
Implements iterative radix-2 Cooley-Tukey FFT, Bleichenbacher sort-and-difference
range reduction, multi-stage bit peeling + bounded-interval EC-BSGS finishing,
and 100% end-to-end [n]P = Q verification on synthetic ell in {1, 2} HNP instances.
"""
import cmath
import json
import math
import random
import time

INSTANCES = {
    "I-002": {
        "bits": 32,
        "p": 2705429201, "a": 2326774431, "b": 562455903,
        "P": (1058556315, 2126765909),
        "r": 676359617, "h": 4,
    },
    "I-003": {
        "bits": 40,
        "p": 754188828643, "a": 185973664824, "b": 18222390091,
        "P": (388651009367, 431926850782),
        "r": 754189915343, "h": 1,
    },
    "I-004": {
        "bits": 48,
        "p": 162565009918319, "a": 51543341338057, "b": 3593586202510,
        "P": (55781383506107, 38461373721516),
        "r": 162565010571311, "h": 1,
    },
}


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def fft_radix2(buf):
    """In-place iterative radix-2 Cooley-Tukey FFT; returns (buf, butterfly_ops)."""
    n = len(buf)
    bits = n.bit_length() - 1
    for i in range(n):
        j = 0
        x = i
        for _ in range(bits):
            j = (j << 1) | (x & 1)
            x >>= 1
        if j > i:
            buf[i], buf[j] = buf[j], buf[i]
    ops = 0
    length = 2
    while length <= n:
        half = length >> 1
        ang = -2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for start in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = buf[start + k]
                v = buf[start + k + half] * w
                buf[start + k] = u + v
                buf[start + k + half] = u - v
                w *= wlen
            ops += half
        length <<= 1
    return buf, ops


def bounded_bsgs(P, Q_rem, center, radius, p, a):
    """Exact EC-BSGS on [center - radius, center + radius]; returns (alpha, ec_ops)."""
    # Shift target: Q_shift = Q_rem - [center - radius]P, search in [0, 2*radius]
    lo = center - radius
    span = 2 * radius + 1
    m = math.isqrt(span) + 1
    Q_shift = ec_add(Q_rem, ec_mul(-lo, P, p, a), p, a)
    ec_ops = lo.bit_length() + 1
    table = {}
    R = None
    for j in range(m):
        table[R] = j
        R = ec_add(R, P, p, a)
    ec_ops += m
    neg_mP = ec_mul(-m, P, p, a)
    ec_ops += m.bit_length()
    G = Q_shift
    for i in range(m + 1):
        if G in table:
            return lo + i * m + table[G], ec_ops + i
        G = ec_add(G, neg_mP, p, a)
    return None, ec_ops + m


def bleichenbacher_reduce(samples, n, rounds):
    """
    Bleichenbacher sort-and-difference range reduction.
    Each sample is (t_i, u_i) with (t_i * alpha + u_i) mod n in [0, n / 2^ell).
    Returns (reduced_samples, sort_cmp_ops).
    """
    cur = list(samples)
    ops = 0
    for _ in range(rounds):
        cur.sort(key=lambda x: x[0])
        m = len(cur)
        ops += int(m * math.log2(max(2, m)))
        nxt = []
        for i in range(m - 1):
            t1, u1 = cur[i]
            t2, u2 = cur[i + 1]
            dt = t2 - t1
            if dt > 0:
                du = (u2 - u1) % n
                nxt.append((dt, du))
        cur = nxt
    return cur, ops


def solve_hnp_bleichenbacher_fft(inst, ell, seed, m_samples, fft_bits, max_rounds):
    """
    Generate synthetic ell-bit MSB-leakage HNP instance on inst, recover secret alpha
    via Bleichenbacher range reduction + iterative FFT bias amplification + bounded BSGS,
    and verify [alpha]P == Q.
    """
    p, a, P, r = inst["p"], inst["a"], inst["P"], inst["r"]
    rng = random.Random(seed)
    alpha_true = rng.randrange(1, r)
    Q = ec_mul(alpha_true, P, p, a)

    # Generate m_samples synthetic HNP pairs: k_i = (t_i * alpha_true + u_i) mod r in [0, bound)
    bound = r >> ell
    samples = []
    for _ in range(m_samples):
        t_i = rng.randrange(1, r)
        k_i = rng.randrange(0, bound)
        u_i = (k_i - t_i * alpha_true) % r
        samples.append((t_i, u_i))

    # Iterative peeling: recover alpha from MSB to LSB in chunks using Bleichenbacher + FFT
    N_fft = 1 << fft_bits
    alpha_est = 0
    rem_bits = r.bit_length()
    total_sort_ops = 0
    total_fft_ops = 0
    total_rounds = 0
    peak_samples = m_samples

    # Target residual <= 14 bits (radius <= 2^13 -> BSGS <= 180 EC ops)
    cur_samples = samples
    scale = 1  # we maintain alpha_true = alpha_est + delta, with 0 <= delta < r // scale (approx)
    # Specifically, track exact window [lo, hi] containing alpha_true, shrinking by ~2^(fft_bits - 3) per stage
    # Using shift: delta = alpha_true - alpha_est in [-half_span, half_span]
    # Substitute t'_i = (t_i * half_span_scale) or simply reduce t_i to fit inside N_fft * (r / span)!
    # Cleanest exact formulation:
    # Given |delta| < W, we want t_i * delta / r to be indexed by bin j = round(t_i * W / r) in [0, N_fft)!
    # That requires t_i < N_fft * r / (2 * W), i.e. t_i <= (r * N_fft) // (2 * W).
    # For stage 0: W = r/2 -> need t_i < N_fft (so rounds shrink t_i from log2(r) down to fft_bits).
    # For stage s: W = r / 2^{s * step_bits} -> need t_i < N_fft * 2^{s * step_bits} (FEWER reduction rounds needed!).

    W = r // 2
    alpha_est = r // 2
    stage = 0
    while W > (1 << 13) and stage < 8:
        # Target t_max so that t_i * (2*W) / r < N_fft -> t_max = (N_fft * r) // (2 * W)
        t_max = (N_fft * r) // (2 * W)
        # Estimate needed reduction rounds from current sample size m_samples
        log_m = math.log2(m_samples)
        need_bits = max(0.0, math.log2(r) - math.log2(max(1, t_max)))
        # Choose rounds (at most max_rounds)
        rounds = min(max_rounds, max(0, int(math.ceil(need_bits / max(1.0, log_m - 1.5)))))
        # Shift samples by current alpha_est: u'_i = (u_i + t_i * alpha_est) mod r
        shifted = [(t_i, (u_i + t_i * alpha_est) % r) for (t_i, u_i) in samples]
        if rounds > 0:
            red, s_ops = bleichenbacher_reduce(shifted, r, rounds)
            total_sort_ops += s_ops
            total_rounds += rounds
        else:
            red = shifted

        # Filter samples with 0 < t_i < t_max (bin index in [0, N_fft))
        # Map t_i -> bin b = int(t_i * (2 * W) * N_fft / (r * N_fft)) = int(t_i * 2 * W / r) in [0, N_fft)
        # Wait: phase is 2*pi * (t_i * delta + u'_i) / r.
        # Write delta = (2*W / N_fft) * w_bin - W, or simply delta = (2*W / N_fft) * w_signed where w_signed in [-N_fft/2, N_fft/2).
        # Then t_i * delta / r = (t_i * 2 * W / (r * N_fft)) * w_signed = bin_idx * w_signed / N_fft
        # where bin_idx = round(t_i * 2 * W / r) in [0, N_fft)!
        # Check: if t_i < t_max = (N_fft * r) / (2 * W), then bin_idx = round(t_i * 2 * W / r) < N_fft!
        hist = [0.0 + 0.0j] * N_fft
        used = 0
        inv_r = 1.0 / r
        two_pi = 2.0 * math.pi
        scale_bin = (2.0 * W) / r
        for t_i, u_i in red:
            if t_i < t_max:
                b_idx = int(round(t_i * scale_bin))
                if 0 <= b_idx < N_fft:
                    ang = two_pi * (u_i * inv_r)
                    # Note: k_i = t_i*delta + u'_i => exp(-2*pi*i * (t_i*delta + u'_i)/r) has peak at +delta
                    # Sum_b hist[b] * exp(-2*pi*i * b * w / N_fft) where hist[b] = sum exp(-2*pi*i * u'_i / r)
                    hist[b_idx] += complex(math.cos(ang), -math.sin(ang))
                    used += 1

        spec, f_ops = fft_radix2(hist)
        total_fft_ops += f_ops

        # Find peak in [-N_fft/2, N_fft/2)
        best_w = 0
        best_mag = -1.0
        for w in range(N_fft):
            mag = abs(spec[w])
            if mag > best_mag:
                best_mag = mag
                best_w = w
        w_signed = best_w if best_w < (N_fft // 2) else best_w - N_fft
        # Update alpha_est by delta_est = round(w_signed * (2 * W) / N_fft)
        delta_est = int(round(w_signed * (2.0 * W) / N_fft))
        alpha_est = (alpha_est + delta_est) % r
        # Shrink window W conservatively by factor N_fft / 16 (at least 4 bits safety margin for quantization)
        W = max(1 << 12, (W * 16) // N_fft)
        stage += 1

    # Final exact recovery via bounded EC-BSGS on [alpha_est - 2*W, alpha_est + 2*W]
    rec, bsgs_ops = bounded_bsgs(P, Q, alpha_est, 2 * W, p, a)
    assert rec is not None, f"BSGS failed on {inst} ell={ell}: est={alpha_est}, true={alpha_true}, W={W}"
    rec %= r
    assert rec == alpha_true and ec_mul(rec, P, p, a) == Q

    # Memory estimate: m_samples tuples of 2 ints (~64 bytes) + N_fft complex (~16 bytes)
    mem_kb = round((peak_samples * 64 + N_fft * 16) / 1024.0, 1)
    return {
        "recovered": True,
        "m_samples": m_samples,
        "fft_bits": fft_bits,
        "stages": stage,
        "reduction_rounds": total_rounds,
        "sort_ops": total_sort_ops,
        "fft_ops": total_fft_ops,
        "bsgs_ec_ops": bsgs_ops,
        "total_ops": total_sort_ops + total_fft_ops + bsgs_ops,
        "mem_kb": mem_kb,
    }


def main():
    t0 = time.time()
    # Parameter schedule per (instance, ell): (m_samples, fft_bits, max_rounds)
    configs = [
        ("I-002", 2, 2048, 11, 2),
        ("I-002", 1, 8192, 11, 2),
        ("I-003", 2, 4096, 12, 3),
        ("I-003", 1, 16384, 12, 2),
        ("I-004", 2, 8192, 12, 3),
        ("I-004", 1, 32768, 12, 2),
    ]
    rows = []
    all_ok = True
    for idx, (name, ell, m_samp, fbits, mrounds) in enumerate(configs):
        inst = INSTANCES[name]
        res = solve_hnp_bleichenbacher_fft(inst, ell, 47200 + idx, m_samp, fbits, mrounds)
        rho_ops = round(math.sqrt(math.pi * inst["r"] / 4.0))
        res["instance"] = name
        res["bits"] = inst["bits"]
        res["r"] = inst["r"]
        res["ell"] = ell
        res["rho_neg_ops"] = rho_ops
        res["work_ratio_to_rho"] = round(res["total_ops"] / rho_ops, 3)
        rows.append(res)
        all_ok = all_ok and res["recovered"]
        print(
            f"  {name} ({inst['bits']}b, ell={ell}): m={m_samp:5d} rounds={res['reduction_rounds']} "
            f"fft_ops={res['fft_ops']:6d} sort_ops={res['sort_ops']:7d} bsgs={res['bsgs_ec_ops']:4d} "
            f"mem={res['mem_kb']:6.1f}KB vs rho={rho_ops:9d} [VERIFIED]"
        )

    elapsed = round(time.time() - t0, 3)
    summary = {
        "ok": all_ok,
        "instances_tested": len(rows),
        "all_ec_dlogs_verified": all_ok,
        "i002_ell2_total_ops": rows[0]["total_ops"],
        "i002_ell1_total_ops": rows[1]["total_ops"],
        "i003_ell2_total_ops": rows[2]["total_ops"],
        "i003_ell1_total_ops": rows[3]["total_ops"],
        "i004_ell2_total_ops": rows[4]["total_ops"],
        "i004_ell1_total_ops": rows[5]["total_ops"],
        "i004_ell1_m_samples": rows[5]["m_samples"],
        "i004_ell2_m_samples": rows[4]["m_samples"],
        "elapsed_s": elapsed,
    }
    print(f"All {len(rows)}/6 end-to-end Bleichenbacher+FFT HNP-ECDLP solves verified in {elapsed}s")
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
