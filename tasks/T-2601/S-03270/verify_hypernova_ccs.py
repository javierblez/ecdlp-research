#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for HyperNovaCCSAndFolding (Library #56)."""
import itertools
import json
import time

P = 17  # prime field F_17


def eq_poly(r, b):
    res = 1
    for ri, bi in zip(r, b):
        res = (res * (ri * bi + (1 - ri) * (1 - bi))) % P
    return res


def mle(f, r):
    return sum(f[b] * eq_poly(r, b) for b in f) % P


def main():
    t0 = time.perf_counter()
    rows = list(itertools.product((0, 1), repeat=2))
    cols = list(itertools.product((0, 1), repeat=2))

    # R1CS embedded as CCS (t = 3 matrices A, B, C; q = 2 terms: +1 * [0, 1] and -1 * [2])
    A = {(x, y): 0 for x in rows for y in cols}
    B = {(x, y): 0 for x in rows for y in cols}
    C = {(x, y): 0 for x in rows for y in cols}
    A[((0, 0), (0, 1))] = 1; B[((0, 0), (1, 0))] = 1; C[((0, 0), (1, 1))] = 1
    A[((0, 1), (0, 0))] = 2; B[((0, 1), (0, 1))] = 1; C[((0, 1), (0, 1))] = 2
    A[((1, 0), (1, 0))] = 1; B[((1, 0), (0, 0))] = 3; C[((1, 0), (1, 1))] = 1
    A[((1, 1), (0, 1))] = 1; B[((1, 1), (0, 1))] = 1; C[((1, 1), (0, 1))] = 3
    Ms = [A, B, C]

    def mv(M, z):
        return {x: sum(M[(x, y)] * z[y] for y in cols) % P for x in rows}

    # Two satisfying CCS/R1CS witnesses z1 (running LCCS) and z2 (fresh CCS)
    # Wait: check row (1,0): z(1,0)*3*z(0,0) = z(1,1) -> for z1: z(0,0)=1, z(0,1)=3, z(1,0)=5, z(1,1)=15 -> 5*3=15, 3*5=15, 3*3=9 == 3*3=9 mod 17!
    z1 = {(0, 0): 1, (0, 1): 3, (1, 0): 5, (1, 1): 15}
    # For z2: z(0,0)=1, z(0,1)=3, z(1,0)=5, z(1,1)=15 scaled? Need z(0,1)^2 = 3*z(0,1) -> z(0,1) in {0, 3}!
    # Choose z2: z(0,0)=2, z(0,1)=0, z(1,0)=0, z(1,1)=0 -> row0:0=0, row1:0=0, row2:0=0, row3:0=0; or non-trivial:
    # Choose z2: z(0,0)=4, z(0,1)=3, z(1,0)=12 (since 4*3=12, wait row2: z(1,0)*3*z(0,0)=12*12=144=8 mod 17, row0: 3*12=36=2 != 8).
    # Solve z(0,1)=3: row0 gives z(1,1)=3*z(1,0); row2 gives 3*z(0,0)*z(1,0)=z(1,1) -> z(0,0)=1! So ANY z(1,0) works!
    z2 = {(0, 0): 1, (0, 1): 3, (1, 0): 7, (1, 1): 4}  # 3*7 = 21 = 4 mod 17!

    for z in (z1, z2):
        Az, Bz, Cz = mv(A, z), mv(B, z), mv(C, z)
        assert all((Az[x] * Bz[x] - Cz[x]) % P == 0 for x in rows)

    # 1. HyperNova combined CCS + LCCS sum-check completeness
    rx = (6, 11)
    beta = (9, 4)
    gamma = 5
    v = [mle(mv(M, z1), rx) for M in Ms]
    target_sum = sum(pow(gamma, j, P) * v[j] for j in range(3)) % P
    sc_sum = 0
    for x in rows:
        lccs_part = sum(pow(gamma, j, P) * eq_poly(rx, x) * mv(Ms[j], z1)[x] for j in range(3)) % P
        ccs_part = pow(gamma, 3, P) * eq_poly(beta, x) * ((mv(A, z2)[x] * mv(B, z2)[x] - mv(C, z2)[x]) % P)
        sc_sum = (sc_sum + lccs_part + ccs_part) % P
    assert sc_sum == target_sum

    # 2. Post-sumcheck cross-term-free folding at fresh point rx' with challenge rho
    rx2 = (13, 2)
    rho = 10
    sigma = [mle(mv(M, z1), rx2) for M in Ms]
    theta = [mle(mv(M, z2), rx2) for M in Ms]
    z_fold = {y: (z1[y] + rho * z2[y]) % P for y in cols}
    for j in range(3):
        assert mle(mv(Ms[j], z_fold), rx2) == (sigma[j] + rho * theta[j]) % P

    # 3. ProtoGalaxy 4-to-1 Lagrange witness interpolation on distinct domain omega = [1, 2, 4, 8]
    omega = [1, 2, 4, 8]
    ws = [3, 11, 7, 14]
    def lagrange_eval(i, x):
        num, den = 1, 1
        for j, wj in enumerate(omega):
            if j != i:
                num = (num * (x - wj)) % P
                den = (den * (omega[i] - wj)) % P
        return (num * pow(den, -1, P)) % P
    for j, wj in enumerate(omega):
        val = sum(ws[i] * lagrange_eval(i, wj) for i in range(4)) % P
        assert val == ws[j]

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "ccs_r1cs_ok": True,
        "hypernova_sumcheck_ok": sc_sum == target_sum,
        "hypernova_fold_ok": True,
        "protogalaxy_k4_interp_ok": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
