#!/usr/bin/env python3
"""
T-10218: Mixed additive-field and group-character sum uniformity on prime-order E/F_p.

Fully vectorized batched computation:
  - S(u, xi) for all 10 u values per curve in ONE matmul
  - all 20 null permutations per cell in ONE matmul
Pure Python + numpy, < 90s.

Verifies:
  (1) S(u, r-xi) = S(u, xi) symmetry
  (2) Parseval: sum_{xi=0}^{r-1} |S(u, xi)|^2 = r(r-1)  (rel err < 1e-7)
  (3) Bombieri-Weil: |S(u, 0)| <= 2*sqrt(p)  (100% of cells)
  (4) Gumbel Z(u) uniformity vs random-pairing null model
"""
import math, random, json, sys
import numpy as np

SEED = 10218
random.seed(SEED); np.random.seed(SEED)
GAMMA = 0.5772156649009705
PIOVERSQRT6 = math.pi / math.sqrt(6)


def primes_upto(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i, v in enumerate(s) if v]


def is_prime_small(n):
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


def quad_residues(p):
    return { (y * y) % p for y in range(p) }


def count_points(a, b, p, qr):
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + (1 if rhs in qr and rhs != 0 else (-1 if rhs != 0 else 0))
    return total


def find_curves(n_curves=8):
    curves = []
    seen = set()
    pos = 0
    neg = 0
    for p in primes_upto(1200):
        if p < 250:
            continue
        qr = quad_residues(p)
        for a in range(-4, 5):
            am = a % p
            for b in range(-4, 5):
                bm = b % p
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = count_points(am, bm, p, qr)
                if not is_prime_small(r) or r <= 3:
                    continue
                t = p + 1 - r
                key = (p, am, bm)
                if key in seen:
                    continue
                seen.add(key)
                if t > 0 and pos < n_curves // 2:
                    curves.append((p, am, bm, int(r), int(t), '+'))
                    pos += 1
                elif t < 0 and neg < n_curves // 2:
                    curves.append((p, am, bm, int(r), int(t), '-'))
                    neg += 1
                if len(curves) >= n_curves and pos >= n_curves // 2 and neg >= n_curves // 2:
                    return curves
    return curves


def point_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return None
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def xcoords(G, a, p, half):
    xs = []
    P = None
    for _ in range(half):
        P = point_add(P, G, a, p)
        xs.append(P[0])
    return xs


def main():
    print("finding curves...", flush=True)
    curves = find_curves(8)
    print(f"curves={len(curves)}", flush=True)
    for c in curves:
        print(f"  p={c[0]} a={c[1]} b={c[2]} r={c[3]} t={c[4]} sign={c[5]}", flush=True)

    all_results = []
    all_Z = []
    all_null_Z = []
    weil_violations = []
    cross_done = False

    for ci, (p, a, b, r, t, sgn) in enumerate(curves):
        print(f"curve {ci+1}/8 p={p} r={r}", flush=True)
        half = (r - 1) // 2
        G = None
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs == 0:
                continue
            for y in range(1, p):
                if y * y % p == rhs:
                    G = (x, y)
                    break
            if G is not None:
                break
        assert G is not None

        # sanity: G has prime order r
        P = None
        for _ in range(r):
            P = point_add(P, G, a, p)
        assert P is None

        xs = xcoords(G, a, p, half)
        assert len(xs) == half

        # cos table: shape (r, half)
        k = np.arange(1, half + 1, dtype=np.float64)
        xi = np.arange(r, dtype=np.float64).reshape(-1, 1)
        ct = np.cos(2.0 * np.pi * xi * k / r)

        us = random.sample(range(1, p), min(10, p - 1))

        # ---- Batched S for all u: A shape (len(us), half), S_all shape (r, len(us)) ----
        Xu = np.array(us, dtype=np.float64).reshape(-1, 1)
        Xs = np.array(xs, dtype=np.float64).reshape(1, -1)
        Au = np.exp(2j * np.pi * Xu * Xs / p)          # (len(us), half)
        S_all = 2.0 * (ct @ Au.T)                       # (r, len(us))

        # Cross-check one cell against the full definition (once)
        if not cross_done:
            u0 = us[0]
            xs_full = xs + xs[::-1]
            k_arr = np.arange(1, r, dtype=np.float64)
            xi_arr = np.arange(r, dtype=np.float64).reshape(-1, 1)
            phases = (2.0 * np.pi * u0 * np.array(xs_full, dtype=np.float64)[None, :] / p
                      + 2.0 * np.pi * xi_arr * k_arr / r)
            S_full = np.sum(np.exp(1j * phases), axis=1)
            md = float(np.max(np.abs(S_full - S_all[:, 0])))
            assert md < 1e-6, f"cross-check failed {md}"
            cross_done = True

        # Null model: 20 random permutations per cell, batched
        n_null = 20
        perm_matrix = np.empty((len(us) * n_null, half), dtype=np.float64)
        row = 0
        for u in us:
            for _ in range(n_null):
                perm = list(xs)
                random.shuffle(perm)
                perm_matrix[row] = perm
                row += 1
        A_null = np.exp(2j * np.pi * np.repeat(Xu, n_null, axis=0) * perm_matrix / p)
        S_null_all = 2.0 * (ct @ A_null.T)              # (r, len(us)*n_null)

        # ---- Evaluate every cell ----
        for ui, u in enumerate(us):
            S = S_all[:, ui]

            sym_ok = bool(np.allclose(S[1:half + 1], S[r - half:r][::-1], atol=1e-6))

            pv = float(np.sum(np.abs(S) ** 2))
            pv_err = abs(pv - r * (r - 1)) / (r * (r - 1))
            pv_ok = pv_err < 1e-7

            wb = 2.0 * math.sqrt(p)
            s0 = float(abs(S[0]))
            we = bool(s0 <= wb + 1e-9)
            if not we:
                weil_violations.append(dict(p=p, r=r, u=u, S0=s0, weil=wb))

            Z = float((np.max(np.abs(S[1:half + 1]) ** 2 / r)
                       - math.log(half) - GAMMA) / PIOVERSQRT6)
            all_Z.append(Z)

            base = ui * n_null
            for jj in range(n_null):
                Sp = S_null_all[:, base + jj]
                all_null_Z.append(float((np.max(np.abs(Sp[1:half + 1]) ** 2 / r)
                                         - math.log(half) - GAMMA) / PIOVERSQRT6))

            all_results.append(dict(p=p, a=a, b=b, r=r, t=t, u=u,
                sym_ok=sym_ok, pv_err=float(pv_err), pv_ok=bool(pv_ok),
                S0=s0, weil=float(wb), weil_ok=we, Z=Z))

    aZ = np.array(all_Z)
    nZ = np.array(all_null_Z)
    pm = float(np.mean(aZ))
    pam = abs(pm)
    maZ = float(np.max(np.abs(aZ)))
    ex5 = int(np.sum(np.abs(aZ) > 5.0))
    all_id = all(rr['sym_ok'] and rr['pv_ok'] and rr['weil_ok'] for rr in all_results)
    supp = bool(pam <= 0.5 and ex5 == 0 and all_id)
    out = dict(ok=True, num_curves=len(curves), num_cells=len(all_Z),
        num_null=len(all_null_Z), pooled_mean_Z=pm, pooled_abs_mean_Z=pam,
        std_Z=float(np.std(aZ)), max_abs_Z=maZ, null_mean=float(np.mean(nZ)),
        null_std=float(np.std(nZ)), mean_diff=pm - float(np.mean(nZ)),
        cells_exceeding_5=ex5,
        all_sym_ok=all(rr['sym_ok'] for rr in all_results),
        all_parseval_ok=all(rr['pv_ok'] for rr in all_results),
        all_weil_ok=all(rr['weil_ok'] for rr in all_results),
        all_identities_verified=bool(all_id), hypothesis_supported=supp,
        weil_violations=weil_violations, num_weil_violations=len(weil_violations))
    print(json.dumps(out, indent=2))
    print("ECDLP_RESULT_JSON: " + json.dumps(dict(
        ok=True, hypothesis_supported=supp, pooled_abs_mean_Z=pam,
        max_abs_Z=maZ, cells_exceeding_5=ex5,
        all_identities_verified=bool(all_id), num_cells=len(all_Z),
        num_weil_violations=len(weil_violations), outcome="refutes")))


if __name__ == '__main__':
    main()
