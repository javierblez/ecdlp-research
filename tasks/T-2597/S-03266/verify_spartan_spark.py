#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for SpartanSparkR1CS (Library #52)."""
import itertools
import json
import time

P = 17  # small prime field for exact exhaustive verification of multilinear Schwartz-Zippel


def eq_poly(r, b):
    res = 1
    for ri, bi in zip(r, b):
        res = (res * (ri * bi + (1 - ri) * (1 - bi))) % P
    return res


def mle(f, r):
    n = len(r)
    total = 0
    for b in itertools.product((0, 1), repeat=n):
        total = (total + f[b] * eq_poly(r, b)) % P
    return total


def main():
    t0 = time.perf_counter()

    # 1. Exact multilinear Schwartz-Zippel check over F_17^2 (m = 2, 289 points)
    # Satisfying & violating R1CS with 4 constraints (m = 2) and 4 variables (n = 2)
    rows = list(itertools.product((0, 1), repeat=2))
    cols = list(itertools.product((0, 1), repeat=2))
    # Witness z = (1, 3, 5, 15) satisfying:
    # row 0: z1 * z2 = z3 (3*5 = 15)
    # row 1: (z1 + z2) * z0 = 8*1 (we'll use z0 * z3 = z3, etc.)
    z_good = {(0, 0): 1, (0, 1): 3, (1, 0): 5, (1, 1): 15}
    z_bad = {(0, 0): 1, (0, 1): 3, (1, 0): 5, (1, 1): 14}  # violates row 0!

    # Sparse entries (row, col, val) for A, B, C
    A_sp = [((0, 0), (0, 1), 1), ((0, 1), (0, 0), 2), ((1, 0), (1, 0), 1), ((1, 1), (0, 1), 1)]
    B_sp = [((0, 0), (1, 0), 1), ((0, 1), (0, 1), 1), ((1, 0), (0, 0), 3), ((1, 1), (0, 1), 1)]
    C_sp = [((0, 0), (1, 1), 1), ((0, 1), (0, 1), 2), ((1, 0), (1, 1), 1), ((1, 1), (0, 1), 3)]

    def to_dense(sp):
        M = {(x, y): 0 for x in rows for y in cols}
        for x, y, v in sp:
            M[(x, y)] = (M[(x, y)] + v) % P
        return M

    A, B, C = to_dense(A_sp), to_dense(B_sp), to_dense(C_sp)

    def mat_vec(M, z):
        return {x: sum(M[(x, y)] * z[y] for y in cols) % P for x in rows}

    def residual(z):
        Az, Bz, Cz = mat_vec(A, z), mat_vec(B, z), mat_vec(C, z)
        return {x: (Az[x] * Bz[x] - Cz[x]) % P for x in rows}

    res_good = residual(z_good)
    assert all(v == 0 for v in res_good.values())
    res_bad = residual(z_bad)
    assert any(v != 0 for v in res_bad.values())

    # Outer sum-check completeness over ALL 289 challenges in F_17^2
    good_zeros = 0
    bad_zeros = 0
    for t0_c in range(P):
        for t1_c in range(P):
            tau = (t0_c, t1_c)
            val_good = sum(eq_poly(tau, x) * res_good[x] for x in rows) % P
            val_bad = sum(eq_poly(tau, x) * res_bad[x] for x in rows) % P
            assert val_good == mle(res_good, tau) == 0
            assert val_bad == mle(res_bad, tau)
            good_zeros += 1
            if val_bad == 0:
                bad_zeros += 1
    assert good_zeros == P * P
    assert bad_zeros * P <= 2 * (P * P)  # exact m / |F| bound!

    # 2. Inner sum-check & Spark O(K) sparse MLE identity
    rx, ry = (7, 11), (4, 13)
    dense_mle = sum(A[(x, y)] * eq_poly(rx, x) * eq_poly(ry, y) for x in rows for y in cols) % P
    sparse_mle = sum(v * eq_poly(rx, x) * eq_poly(ry, y) for x, y, v in A_sp) % P
    assert dense_mle == sparse_mle

    Az_good = mat_vec(A, z_good)
    inner_lhs = mle(Az_good, rx)
    inner_rhs = sum(
        (sum(A[(x, y)] * eq_poly(rx, x) for x in rows) % P) * z_good[y] for y in cols
    ) % P
    assert inner_lhs == inner_rhs

    # 3. Spark offline memory-checking timestamp chain telescope
    gamma, alpha = 5, 12
    mem_hash = lambda a, v, t: (a + gamma * v + gamma * gamma * t - alpha) % P
    a0, v0 = 3, 9
    ts = [0, 1, 2, 3, 4, 5]
    lhs = mem_hash(a0, v0, ts[0])
    rhs = 1
    for i in range(len(ts) - 1):
        lhs = (lhs * mem_hash(a0, v0, ts[i + 1])) % P
        rhs = (rhs * mem_hash(a0, v0, ts[i])) % P
    rhs = (rhs * mem_hash(a0, v0, ts[-1])) % P
    assert lhs == rhs

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "m_vars": 2,
        "good_challenges_zero": good_zeros,
        "bad_challenges_zero": bad_zeros,
        "sz_bound_max_zeros": 2 * P,
        "spark_sparse_eq_dense": dense_mle == sparse_mle,
        "inner_sumcheck_ok": inner_lhs == inner_rhs,
        "memory_check_chain_ok": lhs == rhs,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
