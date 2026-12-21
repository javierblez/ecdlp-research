#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for LigeroAndBrakedownIOP (Library #64)."""
import json
import random
import time

P = 97  # prime field F_97


def rs_encode(u, omega):
    # Evaluate polynomial sum_j u_j * X^j at each omega_c
    out = []
    for x in omega:
        acc = 0
        for coeff in reversed(u):
            acc = (acc * x + coeff) % P
        out.append(acc)
    return out


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122164)

    # Reed-Solomon code [C = 16, N = 4, d_min = 13] over F_97
    M, N, C = 4, 4, 16
    d_min = C - N + 1  # MDS Singleton bound = 13!
    omega = list(range(1, C + 1))

    U = [[rng.randrange(P) for _ in range(N)] for _ in range(M)]
    U_hat = [rs_encode(row, omega) for row in U]

    # 1. Row-combination commutes with linear encoding & tensor bilinear evaluation
    r = [rng.randrange(P) for _ in range(M)]
    qL = [rng.randrange(P) for _ in range(M)]
    qR = [rng.randrange(P) for _ in range(N)]
    comb_msg = [sum(r[i] * U[i][j] for i in range(M)) % P for j in range(N)]
    comb_enc = rs_encode(comb_msg, omega)
    enc_comb = [sum(r[i] * U_hat[i][c] for i in range(M)) % P for c in range(C)]
    assert comb_enc == enc_comb

    v_left = [sum(qL[i] * U[i][j] for i in range(M)) % P for j in range(N)]
    lhs_tensor = sum(v_left[j] * qR[j] for j in range(N)) % P
    rhs_tensor = sum(qL[i] * U[i][j] * qR[j] for i in range(M) for j in range(N)) % P
    assert lhs_tensor == rhs_tensor

    # 2. Minimum-distance soundness: forged v != comb_msg agrees on <= C - d_min = 3 columns
    v_cheat = list(comb_msg)
    v_cheat[0] = (v_cheat[0] + 1) % P
    ev_cheat = rs_encode(v_cheat, omega)
    bad_cols = sum(1 for c in range(C) if ev_cheat[c] == enc_comb[c])
    assert bad_cols <= C - d_min

    # 3. Ligero RS Hadamard quadratic column identity
    V = [[rng.randrange(P) for _ in range(N)] for _ in range(M)]
    V_hat = [rs_encode(row, omega) for row in V]
    # Pointwise polynomial product W_i(X) = U_i(X) * V_i(X) (degree <= 2*N - 2 = 6 < C = 16)
    W_polys = []
    for i in range(M):
        w = [0] * (2 * N - 1)
        for a in range(N):
            for b in range(N):
                w[a + b] = (w[a + b] + U[i][a] * V[i][b]) % P
        W_polys.append(w)
    W_hat = [rs_encode(w, omega) for w in W_polys]
    for c in range(C):
        col_check = sum(r[i] * (U_hat[i][c] * V_hat[i][c] - W_hat[i][c]) for i in range(M)) % P
        assert col_check == 0

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "field_p": P,
        "rs_params": [C, N, d_min],
        "row_combine_commutes": comb_enc == enc_comb,
        "tensor_eval_ok": lhs_tensor == rhs_tensor,
        "cheat_agree_cols": bad_cols,
        "max_allowed_agree": C - d_min,
        "hadamard_all_cols_zero": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
