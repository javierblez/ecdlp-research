#!/usr/bin/env python3
"""Pure-Python stdlib verifier for UOVAndMAYO (Library #94)."""
import json
import random
import time


P_MOD = 251  # finite field F_251


def quad_form(P, x, p=P_MOD):
    n = len(x)
    s = 0
    for i in range(n):
        for j in range(n):
            s = (s + x[i] * P[i][j] * x[j]) % p
    return s


def polar_form(P, x, y, p=P_MOD):
    n = len(x)
    s = 0
    for i in range(n):
        for j in range(n):
            s = (s + (P[i][j] + P[j][i]) * x[i] * y[j]) % p
    return s


def solve_linear_mod(A, b, p=P_MOD):
    """Gaussian elimination mod prime p."""
    m = len(b)
    M = [row[:] + [b[i] % p] for i, row in enumerate(A)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] % p != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], p - 2, p)
        M[col] = [(v * inv) % p for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [(M[r][c] - f * M[col][c]) % p for c in range(m + 1)]
    return [M[i][m] for i in range(m)]


def main():
    t0 = time.perf_counter()

    # UOV parameters over F_251: v_dim = 4 vinegar, o_dim = 3 oil, n = 7, m = 3 equations
    v_dim, o_dim, n, m = 4, 3, 7, 3
    rng = random.Random(42)
    Ps = []
    for eq in range(m):
        P = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i >= v_dim and j >= v_dim:
                    P[i][j] = 0  # oil x oil block is ZERO!
                else:
                    P[i][j] = rng.randrange(P_MOD)
        Ps.append(P)

    # Check oil isotropy & polar vanishing
    o1 = [0, 0, 0, 0, 13, 29, 41]
    o2 = [0, 0, 0, 0, 7, 19, 83]
    for P in Ps:
        assert quad_form(P, o1) == 0
        assert polar_form(P, o1, o2) == 0

    # Secret invertible upper-triangular linear map T on F_251^7
    def T_apply(x):
        return [(x[i] + (3 * x[i + 1] if i + 1 < n else 0)) % P_MOD for i in range(n)]

    def T_inv(y):
        x = [0] * n
        x[n - 1] = y[n - 1] % P_MOD
        for i in range(n - 2, -1, -1):
            x[i] = (y[i] - 3 * x[i + 1]) % P_MOD
        return x

    # Sign 10 random targets using UOV vinegar-linearization
    uov_sigs = 0
    for trial in range(10):
        v = [(trial * 7 + i * 19 + 3) % P_MOD for i in range(v_dim)] + [0] * o_dim
        target = [(trial * 23 + eq * 41 + 9) % P_MOD for eq in range(m)]
        # Build m x o_dim linear system A * o = target - Q(v)
        A = []
        rhs = []
        for eq in range(m):
            row = []
            for j in range(v_dim, n):
                ej = [1 if idx == j else 0 for idx in range(n)]
                row.append(polar_form(Ps[eq], v, ej))
            A.append(row)
            rhs.append((target[eq] - quad_form(Ps[eq], v)) % P_MOD)
        o_sol = solve_linear_mod(A, rhs)
        x_sig = [(v[i] + (o_sol[i - v_dim] if i >= v_dim else 0)) % P_MOD for i in range(n)]
        s = T_inv(x_sig)
        # Verify via public key P_pub(s) = Q(T(s)) == target
        Ts = T_apply(s)
        for eq in range(m):
            assert quad_form(Ps[eq], Ts) == target[eq]
        uov_sigs += 1

    # MAYO k = 3 whipped quadratic map linearization verification
    k = 3
    vs = [[(a * 13 + i * 5 + 1) % P_MOD if i < v_dim else 0 for i in range(n)] for a in range(k)]
    os_ = [[0 if i < v_dim else (a * 29 + i * 11 + 2) % P_MOD for i in range(n)] for a in range(k)]
    E_diag = [7, 13, 19]
    E_cross = [[(a * 3 + b * 5 + 1) % P_MOD for b in range(k)] for a in range(k)]
    for P in Ps:
        lhs = (
            sum(E_diag[a] * quad_form(P, [(vs[a][i] + os_[a][i]) % P_MOD for i in range(n)]) for a in range(k))
            + sum(
                E_cross[a][b]
                * polar_form(
                    P,
                    [(vs[a][i] + os_[a][i]) % P_MOD for i in range(n)],
                    [(vs[b][i] + os_[b][i]) % P_MOD for i in range(n)],
                )
                for a in range(k)
                for b in range(k)
            )
        ) % P_MOD
        rhs = (
            sum(E_diag[a] * quad_form(P, vs[a]) for a in range(k))
            + sum(E_cross[a][b] * polar_form(P, vs[a], vs[b]) for a in range(k) for b in range(k))
            + sum(E_diag[a] * polar_form(P, vs[a], os_[a]) for a in range(k))
            + sum(
                E_cross[a][b] * (polar_form(P, vs[a], os_[b]) + polar_form(P, os_[a], vs[b]))
                for a in range(k)
                for b in range(k)
            )
        ) % P_MOD
        assert lhs == rhs

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "field_p": P_MOD,
        "uov_sigs_verified": uov_sigs,
        "mayo_k3_whipped_verified": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
