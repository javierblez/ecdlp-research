#!/usr/bin/env python3
"""
T-2486 (R49.1): Pure-Python stdlib verifier for Eisenstein G6 action on 2D GLV-NAF scalars,
exact NAF uniqueness and cardinality 2^W * C(L-W+1, W), and G6-orbit finite-r GGM bounds.
"""
import itertools
import json
import math
from fractions import Fraction


def naf_card(L, W):
    if W < 0 or L - W + 1 < W:
        return 0
    return (1 << W) * math.comb(L - W + 1, W)


def glv_naf_card(L1, W1, L2, W2):
    return naf_card(L1, W1) * naf_card(L2, W2)


def gen_nafs(L):
    """Exhaustively enumerate all valid length-L signed NAF vectors (LSB first)."""
    res = []
    def bt(pos, prev_nz, cur):
        if pos == L:
            res.append(tuple(cur))
            return
        cur.append(0)
        bt(pos + 1, False, cur)
        cur.pop()
        if not prev_nz:
            for d in (-1, 1):
                cur.append(d)
                bt(pos + 1, True, cur)
                cur.pop()
    bt(0, False, [])
    return res


def naf_val(vec):
    return sum(d * (1 << i) for i, d in enumerate(vec))


def phi_act(k1, k2, r):
    return ((-k2) % r, (k1 - k2) % r)


def psi_act(k1, k2, r):
    return (k2 % r, (k2 - k1) % r)


def main():
    # 1. Exhaustive NAF uniqueness & cardinality check for L = 1..12
    naf_checks = 0
    total_nafs_checked = 0
    for L in range(1, 13):
        nafs = gen_nafs(L)
        vals = [naf_val(v) for v in nafs]
        assert len(set(vals)) == len(nafs), f"NAF uniqueness failed at L={L}"
        total_nafs_checked += len(nafs)
        by_w = {}
        for v in nafs:
            w = sum(1 for d in v if d != 0)
            by_w[w] = by_w.get(w, 0) + 1
        for W in range(0, (L + 1) // 2 + 1):
            assert by_w.get(W, 0) == naf_card(L, W), f"Count mismatch L={L}, W={W}"
            naf_checks += 1

    # 2. Eisenstein phiAct (order 3) & psiAct = -phiAct (order 6) compatibility over primes r = 1 mod 3
    eisenstein_primes = [7, 13, 19, 31, 37, 43, 61]
    eigen_checks = 0
    for r in eisenstein_primes:
        lams = [x for x in range(r) if (x * x + x + 1) % r == 0]
        assert len(lams) == 2
        lam = lams[0]
        for k1 in range(r):
            for k2 in range(r):
                p1 = phi_act(k1, k2, r)
                p2 = phi_act(*p1, r)
                p3 = phi_act(*p2, r)
                assert p3 == (k1, k2)
                assert (p1[0] + p1[1] * lam) % r == (lam * (k1 + k2 * lam)) % r
                q1 = psi_act(k1, k2, r)
                q2 = psi_act(*q1, r)
                q3 = psi_act(*q2, r)
                assert q3 == ((-k1) % r, (-k2) % r)
                q6 = psi_act(*psi_act(*psi_act(*q3, r), r), r)
                assert q6 == (k1, k2)
                eigen_checks += 1

    # 3. Exact 2D GLV-NAF cardinality and G6-orbit GGM bound samples
    samples = []
    for (L1, W1, L2, W2, t) in [(8, 2, 8, 2, 10), (12, 3, 12, 3, 50), (16, 4, 16, 4, 200)]:
        N = glv_naf_card(L1, W1, L2, W2)
        bnd = Fraction(6 * math.comb(t + 2, 2) + 1, N)
        samples.append({
            "L1": L1, "W1": W1, "L2": L2, "W2": W2, "t": t,
            "glv_naf_card": N,
            "ggm_bound": str(bnd),
            "ggm_bound_float": round(float(bnd), 6),
        })

    out = {
        "ok": True,
        "naf_uniqueness_L_max": 12,
        "naf_weight_cells_checked": naf_checks,
        "total_nafs_enumerated": total_nafs_checked,
        "eisenstein_primes_checked": len(eisenstein_primes),
        "eisenstein_pair_checks": eigen_checks,
        "ggm_samples": samples,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
