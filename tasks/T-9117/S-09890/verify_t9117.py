#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9117 (R1050):
Trace distribution invariant I(E) = #{x in F_p : x^3 + a*x + b is QR} / p
across 200 random admissible prime-field curves spanning 16-24 bits
(40 curves each at 16, 18, 20, 22, 24 bits).

Key exact algebraic identity verified both theoretically and directly:
  #E(F_p) = 1 + 2*N_QR(E) + N_0(E) = p + 1 - t_E
where N_QR(E) = #{x in F_p : ((x^3+ax+b)/p) = +1} (strict QR) and
N_0(E) = #{x in F_p : x^3+ax+b = 0 mod p} = deg gcd(x^3+ax+b, x^p-x) in {0,1,3}.
Hence:
  I_strict(E) = N_QR(E)/p = (#E(F_p) - 1 - N_0(E)) / (2p) = 1/2 - (t_E + N_0(E)) / (2p),
  I_incl(E)   = (N_QR(E)+N_0(E))/p = (#E(F_p) - 1 + N_0(E)) / (2p) = 1/2 - (t_E - N_0(E)) / (2p).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No o(sqrt(r)) or ECDLP security claim.
"""
import json
import math
import random
import sys
import time

SEED = 911701
CURVES_PER_BIT = 40


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def largest_prime_of_bits(bits: int) -> int:
    n = (1 << bits) - 1
    if n % 2 == 0:
        n -= 1
    while not is_prime_trial(n):
        n -= 2
    return n


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# --- Polynomial arithmetic over F_p for exact N_0(E) = deg gcd(x^3+ax+b, x^p-x) ---

def poly_trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_mod(f, g, p):
    f = [c % p for c in f]
    poly_trim(f)
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg:
        shift = len(f) - 1 - dg
        coef = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[shift + i] = (f[shift + i] - coef * g[i]) % p
        poly_trim(f)
    return f


def poly_mul_mod(a, b, mod_poly, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(res, mod_poly, p)


def poly_pow_x_mod(exp, mod_poly, p):
    res = [1]
    base = [0, 1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, mod_poly, p)
        base = poly_mul_mod(base, base, mod_poly, p)
        e >>= 1
    return res


def poly_gcd(a, b, p):
    a = poly_trim([c % p for c in a])
    b = poly_trim([c % p for c in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    return a


def count_f3_roots(a: int, b: int, p: int) -> int:
    """Exact N_0(E) = #{x in F_p : x^3 + a*x + b = 0 mod p} = deg gcd(f, x^p - x)."""
    f = [b % p, a % p, 0, 1]
    xp = poly_pow_x_mod(p, f, p)
    # Subtract x
    if len(xp) < 2:
        xp = xp + [0] * (2 - len(xp))
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(f, xp, p)
    return max(0, len(g) - 1)


# --- Short Weierstrass EC arithmetic (unreduced scalar multiplication) ---

def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    """Unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        m >>= 1
    return R


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            if rng.randrange(2):
                y = (-y) % p
            return (x, y)


def factorize(n: int):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def point_order_given_multiple(P, M: int, a: int, p: int) -> int:
    """Exact order of P given M*P = O."""
    ord_p = M
    for q in factorize(M):
        while ord_p % q == 0 and ec_mul(ord_p // q, P, a, p) is None:
            ord_p //= q
    return ord_p


def bsgs_orders_in_hasse(P, a: int, p: int):
    """Return all integers N in the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    satisfying [N]P = O via baby-step giant-step."""
    bound = math.isqrt(4 * p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    width = hi - lo + 1
    m = math.isqrt(width) + 1

    # Baby steps: j*P for j in [0, m)
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, a, p)

    # First find one N in [lo, hi] with N*P = O, then step by exact order of P
    step = ec_mul(m, P, a, p)
    neg_step = ec_neg(step, p)
    Q = ec_mul(lo, P, a, p)
    hit = None
    for i in range(m + 2):
        # We want (lo + i*m + j)*P = O <=> (lo + i*m)*P = (-j)*P
        neg_Q = ec_neg(Q, p)
        if neg_Q in table:
            cand = lo + i * m + table[neg_Q]
            if lo <= cand <= hi and ec_mul(cand, P, a, p) is None:
                hit = cand
                break
        Q = ec_add(Q, step, a, p)

    if hit is None:
        raise RuntimeError("BSGS failed to find Hasse-interval multiple")

    ord_p = point_order_given_multiple(P, hit, a, p)
    first = hit - ((hit - lo) // ord_p) * ord_p
    cands = []
    val = first
    while val <= hi:
        cands.append(val)
        val += ord_p
    return cands


def count_curve_order(a: int, b: int, p: int, non_res: int, rng: random.Random) -> int:
    """Exact #E(F_p) via Shanks-Mestre BSGS simultaneously on E and its quadratic twist E'."""
    a_tw = (a * non_res * non_res) % p
    b_tw = (b * pow(non_res, 3, p)) % p
    cands = None
    for trial in range(40):
        use_twist = (trial % 2 == 1)
        if not use_twist:
            P = random_point(a, b, p, rng)
            new_cands = set(bsgs_orders_in_hasse(P, a, p))
        else:
            P_tw = random_point(a_tw, b_tw, p, rng)
            tw_cands = bsgs_orders_in_hasse(P_tw, a_tw, p)
            new_cands = {2 * p + 2 - n for n in tw_cands}
        cands = new_cands if cands is None else (cands & new_cands)
        if len(cands) == 1:
            h = next(iter(cands))
            # Independent confirmation on 4 fresh random points on E and E'
            h_tw = 2 * p + 2 - h
            for _ in range(4):
                Q = random_point(a, b, p, rng)
                if ec_mul(h, Q, a, p) is not None:
                    raise RuntimeError("Order check failed on E")
                Qt = random_point(a_tw, b_tw, p, rng)
                if ec_mul(h_tw, Qt, a_tw, p) is not None:
                    raise RuntimeError("Order check failed on twist")
            return h
    raise RuntimeError(f"Ambiguous order for p={p}, a={a}, b={b}: {cands}")


def pearson(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def ranks(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    r = [0.0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and vals[order[j]] == vals[order[i]]:
            j += 1
        avg_rank = 0.5 * (i + j - 1) + 1.0
        for k in range(i, j):
            r[order[k]] = avg_rank
        i = j
    return r


def spearman(xs, ys) -> float:
    return pearson(ranks(xs), ranks(ys))


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    bit_levels = (16, 18, 20, 22, 24)
    primes_by_bit = {b: largest_prime_of_bits(b) for b in bit_levels}

    # Precompute QR lookup table for 16-bit (all 40 curves) and 18-bit (first 5 curves)
    # to directly verify the exact algebraic identity N_QR_direct == (#E - 1 - N_0) // 2.
    qr_tables = {}
    for b in (16, 18):
        p = primes_by_bit[b]
        tbl = bytearray(p)
        for y in range(1, (p + 1) // 2):
            tbl[(y * y) % p] = 1
        qr_tables[b] = tbl

    all_I_strict = []
    all_I_incl = []
    all_h = []
    all_neg_t_norm = []   # -t_E / sqrt(p)
    all_I_centered = []   # sqrt(p) * (2 * I_strict - 1) = -(t_E + N_0) / sqrt(p)
    all_c = []
    all_log2_c = []
    all_N0 = []

    direct_scan_checked = 0
    direct_scan_matched = 0
    r_cert_ok = 0
    hasse_ok = 0
    n0_parity_ok = 0
    total_curves = 0

    out = {
        "task": "T-9117",
        "seed": SEED,
        "curves_per_bit_level": CURVES_PER_BIT,
        "bit_levels_count": len(bit_levels),
        "no_ecdlp_security_claim": True,
    }

    summary_rows = []

    for bits in bit_levels:
        p = primes_by_bit[bits]
        if not is_prime_trial(p) or p.bit_length() != bits:
            violations += 1
        non_res = 2
        while legendre(non_res, p) != -1:
            non_res += 1

        lvl_I_s = []
        lvl_I_i = []
        lvl_h = []
        lvl_c = []
        lvl_log2_c = []
        lvl_t_norm = []
        lvl_direct_ok = 0
        lvl_direct_n = 0

        seen_ab = set()
        for idx in range(CURVES_PER_BIT):
            while True:
                a = rng.randrange(p)
                b = rng.randrange(p)
                disc = (4 * pow(a, 3, p) + 27 * b * b) % p
                if disc != 0 and (a, b) not in seen_ab:
                    seen_ab.add((a, b))
                    break

            h = count_curve_order(a, b, p, non_res, rng)
            t_E = p + 1 - h
            if abs(t_E) <= math.isqrt(4 * p):
                hasse_ok += 1
            else:
                violations += 1

            N0 = count_f3_roots(a, b, p)
            if N0 not in (0, 1, 3):
                violations += 1
            # 2-torsion parity theorem: h is even iff N0 >= 1, and 4 | h if N0 == 3
            if ((h % 2 == 0) == (N0 >= 1)) and (N0 != 3 or h % 4 == 0):
                n0_parity_ok += 1
            else:
                violations += 1

            # Exact algebraic invariant N_QR = (h - 1 - N0) / 2
            if (h - 1 - N0) % 2 != 0:
                violations += 1
            N_QR = (h - 1 - N0) // 2

            # Exhaustive direct O(p) QR-table cross-check on all 40 16-bit curves & first 5 18-bit curves
            if bits == 16 or (bits == 18 and idx < 5):
                lvl_direct_n += 1
                direct_scan_checked += 1
                tbl = qr_tables[bits]
                n_qr_dir = 0
                n_zero_dir = 0
                for x in range(p):
                    val = (x * x * x + a * x + b) % p
                    if val == 0:
                        n_zero_dir += 1
                    elif tbl[val]:
                        n_qr_dir += 1
                if n_qr_dir == N_QR and n_zero_dir == N0:
                    lvl_direct_ok += 1
                    direct_scan_matched += 1
                else:
                    violations += 1

            I_strict = N_QR / p
            I_incl = (N_QR + N0) / p

            # Largest prime factor r of h and prime-subgroup index c = [E(F_p):<P>] = h / r
            fac = factorize(h)
            r = max(fac.keys())
            c = h // r

            # Construct certified generator P of exact order r (unreduced [r]P = O, P != O)
            P_gen = None
            for _ in range(200):
                cand_pt = random_point(a, b, p, rng)
                # Multiply by h // r (or h // r^e if r^2 | h) to project onto E[r]
                e = fac[r]
                Q = ec_mul(h // (r ** e), cand_pt, a, p)
                while Q is not None:
                    Qr = ec_mul(r, Q, a, p)
                    if Qr is None:
                        P_gen = Q
                        break
                    Q = Qr
                if P_gen is not None:
                    break
            if P_gen is not None and ec_mul(r, P_gen, a, p) is None:
                r_cert_ok += 1
            else:
                violations += 1

            # Exact identity residual check: 2*p*I_strict - (h - 1) == -N0
            if (2 * N_QR - (h - 1)) != -N0:
                violations += 1

            sqrt_p = math.sqrt(p)
            lvl_I_s.append(I_strict)
            lvl_I_i.append(I_incl)
            lvl_h.append(float(h))
            lvl_c.append(float(c))
            lvl_log2_c.append(math.log2(c) if c > 0 else 0.0)
            lvl_t_norm.append(-t_E / sqrt_p)

            all_I_strict.append(I_strict)
            all_I_incl.append(I_incl)
            all_h.append(float(h))
            all_neg_t_norm.append(-t_E / sqrt_p)
            all_I_centered.append(sqrt_p * (2.0 * I_strict - 1.0))
            all_c.append(float(c))
            all_log2_c.append(math.log2(c) if c > 0 else 0.0)
            all_N0.append(N0)
            total_curves += 1

        r_Ih = pearson(lvl_I_s, lvl_h)
        r_Ih_incl = pearson(lvl_I_i, lvl_h)
        r_Ic = pearson(lvl_I_s, lvl_c)
        r_Ilogc = pearson(lvl_I_s, lvl_log2_c)
        rho_Ic = spearman(lvl_I_s, lvl_c)
        mean_I = sum(lvl_I_s) / len(lvl_I_s)
        var_tn = sum((x - sum(lvl_t_norm) / len(lvl_t_norm)) ** 2 for x in lvl_t_norm) / len(lvl_t_norm)
        mean_log2c = sum(lvl_log2_c) / len(lvl_log2_c)

        # Within fixed prime p >= 65521, pearson(I_strict, h) must be >= 0.999
        if r_Ih < 0.999 or r_Ih_incl < 0.999:
            violations += 1

        out.update({
            f"b{bits}_p": p,
            f"b{bits}_curves": CURVES_PER_BIT,
            f"b{bits}_direct_qr_ok": lvl_direct_ok,
            f"b{bits}_direct_qr_n": lvl_direct_n,
            f"b{bits}_mean_I_strict": round(mean_I, 8),
            f"b{bits}_pearson_I_h": round(r_Ih, 8),
            f"b{bits}_pearson_I_incl_h": round(r_Ih_incl, 8),
            f"b{bits}_pearson_I_c": round(r_Ic, 6),
            f"b{bits}_pearson_I_log2c": round(r_Ilogc, 6),
            f"b{bits}_spearman_I_c": round(rho_Ic, 6),
            f"b{bits}_mean_log2_c": round(mean_log2c, 4),
            f"b{bits}_var_t_over_sqrtp": round(var_tn, 4),
        })
        summary_rows.append((bits, p, lvl_direct_ok, lvl_direct_n, r_Ih, r_Ic, r_Ilogc, rho_Ic, mean_log2c, var_tn))

    pooled_r_I_h_raw = pearson(all_I_strict, all_h)
    pooled_r_Inorm_tnorm = pearson(all_I_centered, all_neg_t_norm)
    pooled_r_I_c = pearson(all_I_strict, all_c)
    pooled_r_I_log2c = pearson(all_I_strict, all_log2_c)
    pooled_rho_I_c = spearman(all_I_strict, all_c)
    pooled_r_Inorm_log2c = pearson(all_I_centered, all_log2_c)
    pooled_var_tn = sum((x - sum(all_neg_t_norm) / total_curves) ** 2 for x in all_neg_t_norm) / total_curves
    n0_0 = sum(1 for x in all_N0 if x == 0)
    n0_1 = sum(1 for x in all_N0 if x == 1)
    n0_3 = sum(1 for x in all_N0 if x == 3)

    if pooled_r_Inorm_tnorm < 0.9999:
        violations += 1

    ok_all = (
        violations == 0
        and total_curves == 200
        and direct_scan_matched == direct_scan_checked == 45
        and r_cert_ok == 200
        and hasse_ok == 200
        and n0_parity_ok == 200
    )

    out.update({
        "curves_total": total_curves,
        "direct_qr_scan_checked": direct_scan_checked,
        "direct_qr_scan_matched": direct_scan_matched,
        "prime_subgroup_gen_certified": r_cert_ok,
        "hasse_bound_ok": hasse_ok,
        "two_torsion_parity_ok": n0_parity_ok,
        "n0_count_0": n0_0,
        "n0_count_1": n0_1,
        "n0_count_3": n0_3,
        "pooled_pearson_I_h_raw": round(pooled_r_I_h_raw, 6),
        "pooled_pearson_Inorm_neg_tnorm": round(pooled_r_Inorm_tnorm, 8),
        "pooled_pearson_I_c": round(pooled_r_I_c, 6),
        "pooled_pearson_I_log2c": round(pooled_r_I_log2c, 6),
        "pooled_spearman_I_c": round(pooled_rho_I_c, 6),
        "pooled_pearson_Inorm_log2c": round(pooled_r_Inorm_log2c, 6),
        "pooled_var_t_over_sqrtp": round(pooled_var_tn, 4),
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print("| bits | p | direct QR | r(I, h) | r(I, c) | r(I, log2 c) | rho_S(I, c) | mean log2 c | Var(t/sqrt(p)) |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    for bits, p, dok, dn, rIh, rIc, rIlogc, rhoIc, mlogc, vtn in summary_rows:
        print(
            f"| {bits} | {p} | {dok}/{dn} | {rIh:.8f} | {rIc:+.4f} | {rIlogc:+.4f} | {rhoIc:+.4f} | {mlogc:.3f} | {vtn:.4f} |",
            file=sys.stderr,
        )
    print(
        f"Pooled (N={total_curves}): r_raw(I,h)={pooled_r_I_h_raw:+.5f}, "
        f"r(sqrt(p)(2I-1), -t/sqrt(p))={pooled_r_Inorm_tnorm:.8f}, "
        f"r(I,c)={pooled_r_I_c:+.5f}, r(I,log2 c)={pooled_r_I_log2c:+.5f}, "
        f"rho_S(I,c)={pooled_rho_I_c:+.5f}, N0=(0:{n0_0},1:{n0_1},3:{n0_3}), "
        f"direct={direct_scan_matched}/{direct_scan_checked}, r_cert={r_cert_ok}/{total_curves}, "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
