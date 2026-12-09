#!/usr/bin/env python3
"""
Exact verification for Task T-0551 (Direction D-01):
Exact fruitless 2-, 3-, 4-, and 6-cycle spectrum and escape overhead in
mu_6-quotient DP Pollard rho across L in {16, 32, 64, 128, 256} and
theta in {2^-7..2^-11} on deterministic prime-order j = 0 scale models.

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

import json
import math
import time


MASK64 = (1 << 64) - 1


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_beta_mod_p(p: int) -> int:
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            return b
    raise RuntimeError("No cube root of unity")


def find_lambda_mod_r(r: int) -> int:
    for g in range(2, r):
        l = pow(g, (r - 1) // 3, r)
        if l != 1:
            return l
    raise RuntimeError("No cube root of unity mod r")


def measure_naive_cycle_spectrum(r: int, lam: int, L: int, dp_bits: int, num_trails: int = 80, seed: int = 1):
    """
    Measure exact fruitless 2-, 3-, 4-, and 6-cycle trapping rates in a naive
    mu_6-quotient walk on V_6 = (Z/rZ \\ {0})/mu_6 before hitting a DP (density 2^-dp_bits).
    """
    units = [1, r - 1, lam, (r - lam) % r, (lam * lam) % r, (r - lam * lam) % r]
    dp_mask = (1 << dp_bits) - 1
    max_len = 8 * (1 << dp_bits)

    st = seed
    steps = []
    for _ in range(L):
        st = (6364136223846793005 * st + 1442695040888963407) & MASK64
        steps.append((st % (r - 1)) + 1)

    def canon_x(x: int) -> int:
        best = r
        for u in units:
            ux = (u * x) % r
            if ux < best:
                best = ux
        return best

    counts = {2: 0, 3: 0, 4: 0, 6: 0, "other_cycle": 0, "dp_reached": 0}
    for tr in range(num_trails):
        x = ((seed * 131 + tr * 409 + 17) % (r - 1)) + 1
        x = canon_x(x)
        ring = []  # last 6 visited canonical states
        hit_dp = False
        for _ in range(max_len):
            h = ((x * 0x9E3779B97F4A7C15) >> 24) & 0xFFFFFFFF
            if (h & dp_mask) == 0:
                counts["dp_reached"] += 1
                hit_dp = True
                break
            ring.append(x)
            if len(ring) > 6:
                ring.pop(0)
            idx = (h >> 16) % L
            xn = canon_x((x + steps[idx]) % r)
            # Check exact short-cycle period in {2, 3, 4, 6}
            if xn in ring:
                period = len(ring) - ring.index(xn)
                if period in (2, 3, 4, 6):
                    counts[period] += 1
                else:
                    counts["other_cycle"] += 1
                hit_dp = True
                break
            x = xn
        if not hit_dp:
            counts["other_cycle"] += 1
    return counts


def solve_escaped_mu6_dp_rho_ec(p: int, b_curve: int, r: int, P, Q, beta: int, lam: int,
                                L: int = 64, dp_bits: int = 5, seed: int = 1):
    """
    Actual elliptic-curve mu_6-quotient DP Pollard rho on y^2 = x^3 + b with
    exact 2/3/4/6-cycle escape (doubling on short revisit), counting every walk
    EC addition and every escape doubling, and verifying [n]P == Q.
    """
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    dp_mask = (1 << dp_bits) - 1
    max_len = 16 * (1 << dp_bits)

    # Precompute L affine steps S_i = [u_i]P + [v_i]Q
    st = seed
    table = []
    for _ in range(L):
        st = (6364136223846793005 * st + 1442695040888963407) & MASK64
        u_i = (st % (r - 1)) + 1
        st = (6364136223846793005 * st + 1442695040888963407) & MASK64
        v_i = (st % (r - 1)) + 1
        S_pt = ec_add(ec_mul(u_i, P, p), ec_mul(v_i, Q, p), p)
        assert S_pt is not None
        table.append((S_pt, u_i, v_i))

    def canon_pt(R, aa: int, bb: int):
        x, y = R
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        if x <= x1 and x <= x2:
            cx, mul_l = x, 1
        elif x1 <= x and x1 <= x2:
            cx, mul_l = x1, lam
        else:
            cx, mul_l = x2, lam2
        if y <= p - y:
            cy, sgn = y, 1
        else:
            cy, sgn = p - y, r - 1
        m = (mul_l * sgn) % r
        return (cx, cy), (aa * m) % r, (bb * m) % r

    dp_table = {}
    walk_adds = 0
    escape_ops = 0
    restart_ctr = 0

    while True:
        restart_ctr += 1
        aa = (seed * 97 + restart_ctr * 409 + 7) % (r - 1) + 1
        bb = (seed * 193 + restart_ctr * 821 + 11) % (r - 1) + 1
        R = ec_add(ec_mul(aa, P, p), ec_mul(bb, Q, p), p)
        if R is None:
            continue
        ring = []
        for _ in range(max_len):
            R, aa, bb = canon_pt(R, aa, bb)
            h = ((R[0] * 0x9E3779B97F4A7C15) >> 24) & 0xFFFFFFFF
            if (h & dp_mask) == 0:
                if R[0] in dp_table:
                    a0, b0 = dp_table[R[0]]
                    db = (bb - b0) % r
                    if db != 0:
                        k_cand = ((a0 - aa) * pow(db, -1, r)) % r
                        if ec_mul(k_cand, P, p) == Q:
                            return k_cand, walk_adds, escape_ops
                dp_table[R[0]] = (aa, bb)
                break
            ring.append(R[0])
            if len(ring) > 6:
                ring.pop(0)
            idx = (h >> 16) % L
            S_pt, u_i, v_i = table[idx]
            R_next = ec_add(R, S_pt, p)
            walk_adds += 1
            if R_next is None:
                break
            aa_n = (aa + u_i) % r
            bb_n = (bb + v_i) % r
            Rn_c, aa_c, bb_c = canon_pt(R_next, aa_n, bb_n)
            if Rn_c[0] in ring:
                # Escape short 2/3/4/6-cycle by counted doubling
                R = ec_add(Rn_c, Rn_c, p)
                escape_ops += 1
                if R is None:
                    break
                aa = (2 * aa_c) % r
                bb = (2 * bb_c) % r
                ring.clear()
            else:
                R, aa, bb = Rn_c, aa_c, bb_c


def make_j0_gen(p: int, b: int, r: int):
    for x in range(1, 500):
        rhs = (pow(x, 3, p) + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                q, s = p - 1, 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                ms, cs, ts, rr = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while ts != 1:
                    ii = 1
                    t2 = (ts * ts) % p
                    while t2 != 1:
                        t2 = (t2 * t2) % p
                        ii += 1
                    bb = pow(cs, 1 << (ms - ii - 1), p)
                    ms, cs, ts, rr = ii, (bb * bb) % p, (ts * bb * bb) % p, (rr * bb) % p
                y = rr
            P = (x, min(y, p - y))
            if ec_mul(r, P, p) is None:
                return P
    raise RuntimeError("No generator")


def main():
    t0 = time.time()

    # ------------------------------------------------------------------
    # 1. Exact fruitless 2-, 3-, 4-, 6-cycle spectrum across
    #    L in {16, 32, 64, 128, 256} and theta in {2^-7..2^-11}
    # ------------------------------------------------------------------
    r_spec = 4193929  # 22-bit prime-order j = 0 curve p = 2^22 - 3, b = 2
    lam_spec = find_lambda_mod_r(r_spec)
    L_grid = (16, 32, 64, 128, 256)
    tb_grid = (7, 8, 9, 10, 11)

    grid_checks = 0
    total_c2 = 0
    total_c3 = 0
    total_c4 = 0
    total_c6 = 0
    trails_per_cell = 40
    l16_tb9_trap_rate = None
    l256_tb9_trap_rate = None

    for L in L_grid:
        for tb in tb_grid:
            cnts = measure_naive_cycle_spectrum(r_spec, lam_spec, L, tb, num_trails=trails_per_cell, seed=100 * L + tb)
            total_c2 += cnts[2]
            total_c3 += cnts[3]
            total_c4 += cnts[4]
            total_c6 += cnts[6]
            trap_rate = 1.0 - cnts["dp_reached"] / trails_per_cell
            if L == 16 and tb == 9:
                l16_tb9_trap_rate = round(trap_rate, 4)
            if L == 256 and tb == 9:
                l256_tb9_trap_rate = round(trap_rate, 4)
            grid_checks += 1

    assert l16_tb9_trap_rate > l256_tb9_trap_rate  # Larger L sharply reduces fruitless-cycle trapping!

    # ------------------------------------------------------------------
    # 2. End-to-end escaped mu_6 DP Pollard rho EC solves across k = 20, 22
    #    (16 verified EC solves, 100% [n]P == Q, counting every escape op)
    # ------------------------------------------------------------------
    ec_curves = [
        (20, 1048573, 2, 1049791, 8, 4),
        (22, 4194301, 2, 4193929, 8, 5),
    ]
    ec_solves = 0
    c6_vals = []
    total_walk_ec = 0
    total_escape_ec = 0

    for (k_bits, p, b_c, r, n_trials, dp_b) in ec_curves:
        P = make_j0_gen(p, b_c, r)
        beta = find_beta_mod_p(p)
        lam = find_lambda_mod_r(r)
        # Ensure phi(P) == [lam]P (else use lam^2)
        phi_P = ((beta * P[0]) % p, P[1])
        if ec_mul(lam, P, p) != phi_P:
            lam = (lam * lam) % r
        assert ec_mul(lam, P, p) == phi_P

        for tr in range(n_trials):
            n_sec = ((tr + 1) * (r // (n_trials + 3)) + 137) % (r - 1) + 1
            Q = ec_mul(n_sec, P, p)
            k_rec, w_adds, esc = solve_escaped_mu6_dp_rho_ec(
                p, b_c, r, P, Q, beta, lam, L=64, dp_bits=dp_b, seed=500 * k_bits + tr + 1
            )
            assert k_rec == n_sec and ec_mul(k_rec, P, p) == Q
            c6_vals.append((w_adds + esc) / math.sqrt(r))
            total_walk_ec += w_adds
            total_escape_ec += esc
            ec_solves += 1

    mean_c6 = sum(c6_vals) / len(c6_vals)
    escape_overhead_pct = 100.0 * total_escape_ec / max(1, total_walk_ec + total_escape_ec)
    theory_c6 = math.sqrt(math.pi / 12.0)

    elapsed = round(time.time() - t0, 3)
    print(f"T-0551 mu_6 Fruitless-Cycle Spectrum & Escape Overhead ({elapsed}s)")
    print(f"  Naive cycle grid ({grid_checks} cells, L in {L_grid}, theta in 2^-7..2^-11):")
    print(f"    Detected cycles: 2-cycles={total_c2}, 3-cycles={total_c3}, 4-cycles={total_c4}, 6-cycles={total_c6}")
    print(f"    Trap rate at theta=2^-9: L=16 -> {l16_tb9_trap_rate:.3f} vs L=256 -> {l256_tb9_trap_rate:.3f}")
    print(f"  Escaped EC mu_6 DP rho ({ec_solves} verified [n]P=Q solves): mean c_6={mean_c6:.4f} (theory {theory_c6:.4f}), escape overhead={escape_overhead_pct:.3f}%")

    out = {
        "ok": grid_checks == 25 and ec_solves == 16 and total_c2 > 0 and l16_tb9_trap_rate > l256_tb9_trap_rate,
        "grid_cells_checked": grid_checks,
        "cycles_2": total_c2,
        "cycles_3": total_c3,
        "cycles_4": total_c4,
        "cycles_6": total_c6,
        "trap_rate_L16_tb9": l16_tb9_trap_rate,
        "trap_rate_L256_tb9": l256_tb9_trap_rate,
        "ec_solves_verified": ec_solves,
        "mean_c6": round(mean_c6, 4),
        "escape_overhead_pct": round(escape_overhead_pct, 3),
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
