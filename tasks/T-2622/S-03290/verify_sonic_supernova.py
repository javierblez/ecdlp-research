#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Sonic (CCS 2019) & SuperNova (2022) Non-Uniform IVC."""
import json
import time

P = 101  # prime field F_101


def main():
    t0 = time.perf_counter()

    # 1. Sonic Constraint Polynomial Encoding (n = 4 mult gates, Q = 3 linear gates) over F_101
    a = [3, 5, 7, 11]
    b = [13, 17, 19, 23]
    c = [(a[i] * b[i]) % P for i in range(4)]
    u = [[1, 2, 0, 1], [0, 1, 3, 2], [2, 1, 1, 0]]
    v = [[2, 0, 1, 1], [1, 1, 0, 3], [0, 2, 1, 1]]
    w = [[1, 0, 0, 1], [0, 1, 1, 0], [1, 1, 0, 0]]
    k = [
        sum((u[q][i] * a[i] + v[q][i] * b[i] + w[q][i] * c[i]) % P for i in range(4)) % P
        for q in range(3)
    ]

    def sonic_poly_coeffs(a_, b_, c_):
        coeffs = [(a_[i] * b_[i] - c_[i]) % P for i in range(4)]
        for q in range(3):
            lin = sum((u[q][i] * a_[i] + v[q][i] * b_[i] + w[q][i] * c_[i]) % P for i in range(4)) % P
            coeffs.append((lin - k[q]) % P)
        return coeffs

    def poly_eval(coeffs, y):
        acc = 0
        for coef in reversed(coeffs):
            acc = (acc * y + coef) % P
        return acc

    # Valid witness -> polynomial vanishes at ALL 101 challenges!
    valid_coeffs = sonic_poly_coeffs(a, b, c)
    assert all(x == 0 for x in valid_coeffs)
    assert all(poly_eval(valid_coeffs, y) == 0 for y in range(P))

    # Tampered witness -> polynomial nonzero, vanishes on <= n + Q = 7 challenges!
    c_bad = list(c)
    c_bad[2] = (c_bad[2] + 1) % P
    bad_coeffs = sonic_poly_coeffs(a, b, c_bad)
    assert any(x != 0 for x in bad_coeffs)
    false_accepts = sum(1 for y in range(P) if poly_eval(bad_coeffs, y) == 0)
    assert false_accepts <= len(a) + len(k)

    # 2. SuperNova Non-Uniform IVC: M = 4 VM instructions, 12 non-uniform execution steps
    M = 4
    # Initial satisfied relaxed R1CS accumulators (A, B, C, u, E) with A*B = u*C + E
    U = []
    for ell in range(M):
        A, B, C, uu = (ell + 2) % P, (2 * ell + 3) % P, (3 * ell + 5) % P, 1
        E = (A * B - uu * C) % P
        U.append((A, B, C, uu, E))

    trace_pcs = [0, 2, 1, 3, 2, 0, 0, 3, 1, 2, 3, 1]
    for step, pc in enumerate(trace_pcs):
        # Incoming step instance W satisfied for instruction pc
        wA, wB, wC, wu = (step + 7) % P, (3 * step + 11) % P, (5 * step + 13) % P, 1
        wE = (wA * wB - wu * wC) % P
        r = (17 * step + 29) % P
        old_U = list(U)
        A, B, C, uu, E = U[pc]
        T = (A * wB + wA * B - uu * wC - wu * C) % P
        U[pc] = (
            (A + r * wA) % P,
            (B + r * wB) % P,
            (C + r * wC) % P,
            (uu + r * wu) % P,
            (E + r * T + r * r * wE) % P,
        )
        # Verify ALL M accumulators satisfied AND untouched for ell != pc!
        for ell in range(M):
            a_, b_, c_, u_, e_ = U[ell]
            assert (a_ * b_) % P == (u_ * c_ + e_) % P
            if ell != pc:
                assert U[ell] == old_U[ell]

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "sonic_valid_all_y_checked": P,
        "sonic_tampered_false_accepts": false_accepts,
        "supernova_instructions": M,
        "supernova_steps_verified": len(trace_pcs),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
