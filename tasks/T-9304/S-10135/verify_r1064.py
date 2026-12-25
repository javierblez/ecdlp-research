#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9304 (Wave R1064 on T-0001):
Synthetic Velu 2-isogeny transfer + BSGS cost calibration on certified
16-bit, 18-bit, and 20-bit prime-field short-Weierstrass curves E/F_p
with rational 2-torsion and exact order #E(F_p) = 2 * r (r prime)."""

import json
import math
import random
import sys
import time

SEED = 1064


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul(k: int, P, a: int, p: int):
    # Intentionally NO k %= r so [r]P = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    assert disc != 0
    return (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p


def shanks_mestre_order(a: int, b: int, p: int, rng: random.Random) -> int:
    """Exact group order #E(F_p) via Shanks-Mestre BSGS on Hasse interval."""
    bound = 2 * math.isqrt(p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    cands = None
    for _ in range(30):
        # Pick random point on E(F_p)
        P = None
        while P is None:
            x = rng.randrange(0, p)
            rhs = (x * x * x + a * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is not None and y != 0:
                P = (x, y)
        # Baby steps: store -[j]P for j in 0..m-1
        baby = {}
        cur = None
        for j in range(m):
            baby.setdefault(ec_neg(cur, p), []).append(j)
            cur = ec_add(cur, P, a, p)
        # Giant steps: [lo + i*m]P = -[j]P => [lo + i*m + j]P = O
        step = cur  # [m]P
        giant = ec_mul(lo, P, a, p)
        hits = set()
        steps = (span + m - 1) // m + 1
        for i in range(steps):
            if giant in baby:
                for j in baby[giant]:
                    N = lo + i * m + j
                    if lo <= N <= hi:
                        hits.add(N)
            giant = ec_add(giant, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands))
    raise RuntimeError(f"Could not uniquely determine order for a={a}, b={b}, p={p}: {cands}")


def velu_2_isogeny_params(a: int, b: int, x0: int, p: int):
    """Compute Velu 2-isogeny codomain E': y'^2 = x'^3 + a'x' + b' for T=(x0, 0)."""
    assert (x0 * x0 * x0 + a * x0 + b) % p == 0
    v = (3 * x0 * x0 + a) % p
    assert v != 0
    w = (x0 * v) % p
    a_prime = (a - 5 * v) % p
    b_prime = (b - 7 * w) % p
    # Verify E' is nonsingular
    assert (4 * pow(a_prime, 3, p) + 27 * b_prime * b_prime) % p != 0
    return a_prime, b_prime, v


def eval_velu_2(P, x0: int, v: int, p: int):
    """Evaluate Velu 2-isogeny phi: E -> E' with ker(phi) = {O, (x0, 0)}."""
    if P is None:
        return None
    x, y = P
    if x == x0 and y == 0:
        return None
    dx = (x - x0) % p
    inv_dx = pow(dx, -1, p)
    inv_dx2 = (inv_dx * inv_dx) % p
    xp = (x + v * inv_dx) % p
    yp = (y * (1 - v * inv_dx2)) % p
    return (xp, yp)


def eval_dual_velu_2(Q, a: int, b: int, x0: int, a_prime: int, p: int):
    """Evaluate exact dual 2-isogeny hat_phi: E' -> E with ker(hat_phi) = {O, (-2*x0, 0)},
    normalized by isomorphism (x''/4, y''/8) so hat_phi(phi(P)) = [2]P on E."""
    x0_p = (-2 * x0) % p
    v_p = (3 * x0_p * x0_p + a_prime) % p
    img = eval_velu_2(Q, x0_p, v_p, p)
    if img is None:
        return None
    inv4 = pow(4, -1, p)
    inv8 = pow(8, -1, p)
    x_res = (img[0] * inv4) % p
    y_res = (img[1] * inv8) % p
    assert on_curve((x_res, y_res), a, b, p)
    return (x_res, y_res)


def find_certified_2torsion_curve(bits: int, rng: random.Random):
    """Find a certified `bits`-bit prime p and general curve E: y^2 = x^3 + ax + b
    with rational 2-torsion T=(1, 0), j(E) != 0, 1728, j(E') != j(E), and #E(F_p) = 2*r
    with r prime."""
    start_p = (1 << (bits - 1)) + 3
    p = start_p | 1
    while not is_prime(p):
        p += 2
    x0 = 1
    while p < (1 << bits):
        if is_prime(p):
            for a in range(1, 40):
                b = (-(x0 ** 3 + a * x0)) % p
                disc = (4 * pow(a, 3, p) + 27 * b * b) % p
                if disc == 0:
                    continue
                jE = j_invariant(a, b, p)
                if jE in (0, 1728 % p):
                    continue
                N = shanks_mestre_order(a, b, p, rng)
                if N % 2 != 0:
                    continue
                r = N // 2
                if r <= 3 or not is_prime(r) or r == p:
                    continue
                a_p, b_p, v = velu_2_isogeny_params(a, b, x0, p)
                jEp = j_invariant(a_p, b_p, p)
                if jEp == jE:
                    continue
                # Find a generator P of the prime-order-r subgroup
                P = None
                for x in range(2, 200):
                    rhs = (x * x * x + a * x + b) % p
                    y = tonelli_shanks(rhs, p)
                    if y is not None and y != 0:
                        Q = ec_add((x, y), (x, y), a, p)
                        if Q is not None and ec_mul(r, Q, a, p) is None:
                            P = Q
                            break
                if P is None:
                    continue
                # Cross-check Hasse bound and unreduced [r]P = O, [r-1]P = -P
                assert abs(p + 1 - 2 * r) <= 2 * math.isqrt(p)
                assert ec_mul(r, P, a, p) is None
                assert ec_mul(r - 1, P, a, p) == ec_neg(P, p)
                # Also verify #E'(F_p) = 2*r independently via Shanks-Mestre on E'
                N_prime = shanks_mestre_order(a_p, b_p, p, rng)
                assert N_prime == 2 * r
                return {
                    "bits": bits,
                    "p": p,
                    "a": a,
                    "b": b,
                    "x0": x0,
                    "v": v,
                    "a_prime": a_p,
                    "b_prime": b_p,
                    "r": r,
                    "j_E": jE,
                    "j_Eprime": jEp,
                    "P": P,
                }
        p += 2
    raise RuntimeError(f"Failed to find certified {bits}-bit curve")


def bsgs_solve(G, Q, r: int, a: int, p: int):
    """Exact deterministic BSGS returning (n, ops_count) where ops_count counts EC additions."""
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        table[cur] = j
        cur = ec_add(cur, G, a, p)
        ops += 1
    # giant_step = -[m]G
    giant_step = ec_neg(cur, p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            n = i * m + table[gamma]
            if n < r:
                return n, ops
        gamma = ec_add(gamma, giant_step, a, p)
        ops += 1
    raise RuntimeError("BSGS failed to find discrete log")


def ols_slope(xs, ys) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # Certify 16-bit, 18-bit, and flagship 20-bit prime-field 2-torsion curves
    curves = [find_certified_2torsion_curve(bits, rng) for bits in (16, 18, 20)]
    c20 = curves[-1]

    violations = 0
    images_ok = True
    hom_ok = True
    dual_ok = True
    dlog_transfer_ok = True
    bsgs_ok_E = True
    bsgs_ok_Ep = True

    log_rs = []
    log_ops_E = []
    log_ops_Ep = []
    per_bit_summary = {}

    for cv in curves:
        bits = cv["bits"]
        p, a, b, x0, v = cv["p"], cv["a"], cv["b"], cv["x0"], cv["v"]
        a_p, b_p, r, P = cv["a_prime"], cv["b_prime"], cv["r"], cv["P"]
        T = (x0, 0)

        # Kernel and generator image checks
        if eval_velu_2(T, x0, v, p) is not None:
            violations += 1
            hom_ok = False
        P_prime = eval_velu_2(P, x0, v, p)
        if P_prime is None or not on_curve(P_prime, a_p, b_p, p):
            violations += 1
            images_ok = False
        if ec_mul(r, P_prime, a_p, p) is not None:
            violations += 1
            dlog_transfer_ok = False
        if ec_mul(r - 1, P_prime, a_p, p) != ec_neg(P_prime, p):
            violations += 1
            dlog_transfer_ok = False

        # 1. Images on E' across 200 subgroup points (for 20-bit; 60 for 16/18-bit)
        n_img = 200 if bits == 20 else 60
        for _ in range(n_img):
            s = rng.randrange(1, r)
            Q = ec_mul(s, P, a, p)
            Qp = eval_velu_2(Q, x0, v, p)
            if Qp is None or not on_curve(Qp, a_p, b_p, p):
                violations += 1
                images_ok = False

        # 2. Homomorphism phi(U + V) = phi(U) + phi(V) and dual hat_phi(phi(U)) = [2]U
        n_hom = 200 if bits == 20 else 60
        for _ in range(n_hom):
            u_sc = rng.randrange(1, r)
            v_sc = rng.randrange(1, r)
            U = ec_mul(u_sc, P, a, p)
            V = ec_mul(v_sc, P, a, p)
            # Also mix in 2-torsion T on half the tests to verify full E(F_p) homomorphism
            if u_sc & 1:
                U = ec_add(U, T, a, p)
            lhs = eval_velu_2(ec_add(U, V, a, p), x0, v, p)
            rhs = ec_add(eval_velu_2(U, x0, v, p), eval_velu_2(V, x0, v, p), a_p, p)
            if lhs != rhs:
                violations += 1
                hom_ok = False
            # Dual check: hat_phi(phi(U)) = [2]U
            dual_img = eval_dual_velu_2(eval_velu_2(U, x0, v, p), a, b, x0, a_p, p)
            if dual_img != ec_add(U, U, a, p):
                violations += 1
                dual_ok = False

        # 3. Direct dlog transfer phi([n]P) = [n]phi(P) and BSGS paired calibration
        n_bsgs = 50 if bits == 20 else 30
        ops_E_list = []
        ops_Ep_list = []
        for _ in range(n_bsgs):
            n = rng.randrange(1, r)
            Q = ec_mul(n, P, a, p)
            Qp_via_phi = eval_velu_2(Q, x0, v, p)
            Qp_via_mul = ec_mul(n, P_prime, a_p, p)
            if Qp_via_phi != Qp_via_mul:
                violations += 1
                dlog_transfer_ok = False

            n_E, ops_E = bsgs_solve(P, Q, r, a, p)
            if n_E != n or ec_mul(n_E, P, a, p) != Q:
                violations += 1
                bsgs_ok_E = False

            n_Ep, ops_Ep = bsgs_solve(P_prime, Qp_via_phi, r, a_p, p)
            if n_Ep != n or ec_mul(n_Ep, P_prime, a_p, p) != Qp_via_phi:
                violations += 1
                bsgs_ok_Ep = False

            # Pull-back recovery via dual isogeny: hat_phi(Qp) = [2n]P
            Q_back = eval_dual_velu_2(Qp_via_phi, a, b, x0, a_p, p)
            if Q_back != ec_mul((2 * n) % r, P, a, p):
                violations += 1
                dual_ok = False

            ops_E_list.append(ops_E)
            ops_Ep_list.append(ops_Ep)

        mean_E = sum(ops_E_list) / len(ops_E_list)
        mean_Ep = sum(ops_Ep_list) / len(ops_Ep_list)
        log_rs.append(math.log(r))
        log_ops_E.append(math.log(mean_E))
        log_ops_Ep.append(math.log(mean_Ep))
        per_bit_summary[bits] = {
            "p": p,
            "r": r,
            "mean_ops_E": mean_E,
            "mean_ops_Ep": mean_Ep,
            "ratio": mean_Ep / mean_E,
        }

    slope_E = ols_slope(log_rs, log_ops_E)
    slope_Ep = ols_slope(log_rs, log_ops_Ep)

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_r1064.py finished in {elapsed:.3f}s", file=sys.stderr)

    m20 = per_bit_summary[20]
    result = {
        "ok": violations == 0 and images_ok and hom_ok and dual_ok and dlog_transfer_ok and bsgs_ok_E and bsgs_ok_Ep,
        "seed": SEED,
        "p_20bit": c20["p"],
        "p_20bit_bits": c20["p"].bit_length(),
        "a_20bit": c20["a"],
        "b_20bit": c20["b"],
        "a_prime_20bit": c20["a_prime"],
        "b_prime_20bit": c20["b_prime"],
        "r_20bit": c20["r"],
        "r_20bit_bits": c20["r"].bit_length(),
        "j_E_20bit": c20["j_E"],
        "j_Eprime_20bit": c20["j_Eprime"],
        "j_distinct": c20["j_E"] != c20["j_Eprime"],
        "images_on_Eprime": images_ok,
        "homomorphism": hom_ok,
        "dual_isogeny_verified": dual_ok,
        "dlog_transfer": dlog_transfer_ok,
        "bsgs_recovered_E": bsgs_ok_E,
        "bsgs_recovered_Eprime": bsgs_ok_Ep,
        "bsgs_instances_20bit": 50,
        "bsgs_mean_ops_E_20bit": round(m20["mean_ops_E"], 4),
        "bsgs_mean_ops_Eprime_20bit": round(m20["mean_ops_Ep"], 4),
        "bsgs_ops_ratio_20bit": round(m20["ratio"], 6),
        "bsgs_mean_over_sqrt_r_20bit": round(m20["mean_ops_E"] / math.sqrt(c20["r"]), 6),
        "bsgs_loglog_slope_E": round(slope_E, 4),
        "bsgs_loglog_slope_Eprime": round(slope_Ep, 4),
        "curves_certified": len(curves),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
