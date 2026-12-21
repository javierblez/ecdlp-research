#!/usr/bin/env python3
"""Pure-Python stdlib verifier for BGW (STOC 1988) MPC & WOTS+/XMSS (FIPS 205)."""
import hashlib
import json
import time

P = 101  # prime field F_101


def poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def hash_step(x):
    return hashlib.sha256(x).digest()[:16]


def hash_chain(k, x):
    cur = x
    for _ in range(k):
        cur = hash_step(cur)
    return cur


def main():
    t0 = time.perf_counter()

    # 1. BGW Threshold MPC Degree Reduction (n = 5 parties, threshold t = 3 => deg < 3, deg(f*g) <= 4 < 5)
    n, t = 5, 3
    alphas = [1, 2, 3, 4, 5]
    # Recombination weights lambda_i at 0 for all n = 5 points
    lams = []
    for i in range(n):
        num, den = 1, 1
        for j in range(n):
            if j != i:
                num = (num * (-alphas[j])) % P
                den = (den * (alphas[i] - alphas[j])) % P
        lams.append((num * pow(den, -1, P)) % P)

    f_poly = [17, 23, 31]  # secret a = 17, deg 2 < 3
    g_poly = [29, 41, 7]   # secret b = 29, deg 2 < 3
    prod_shares = [(poly_eval(f_poly, a) * poly_eval(g_poly, a)) % P for a in alphas]
    assert sum((lams[i] * prod_shares[i]) % P for i in range(n)) % P == (17 * 29) % P

    # Each party i re-shares prod_shares[i] via degree-2 polynomial h_i
    h_polys = [[prod_shares[i], (13 * i + 5) % P, (19 * i + 11) % P] for i in range(n)]
    # Reduced polynomial H = sum_i lam_i * h_i has degree <= 2 < 3!
    H_poly = [sum((lams[i] * h_polys[i][deg]) % P for i in range(n)) % P for deg in range(t)]
    assert len(H_poly) == t and H_poly[0] == (17 * 29) % P
    for j in range(n):
        local_z = sum((lams[i] * poly_eval(h_polys[i], alphas[j])) % P for i in range(n)) % P
        assert local_z == poly_eval(H_poly, alphas[j])

    # 2. Winternitz OTS (WOTS+, w = 16, L1 = 8 message nibbles, L2 = 2 checksum nibbles)
    w = 16
    L1 = 8
    sk = [hashlib.sha256(f"sk-{i}".encode()).digest()[:16] for i in range(L1 + 2)]
    pk = [hash_chain(w - 1, s) for s in sk]

    def encode_wots(msg_digits):
        csum = sum(w - 1 - d for d in msg_digits)
        c_digits = [csum % w, (csum // w) % w]
        assert c_digits[0] + w * c_digits[1] == csum
        return msg_digits + c_digits

    d1 = [3, 11, 0, 15, 7, 2, 14, 9]
    full1 = encode_wots(d1)
    sig1 = [hash_chain(full1[i], sk[i]) for i in range(L1 + 2)]
    # Verify chain completeness
    for i in range(L1 + 2):
        assert hash_chain(w - 1 - full1[i], sig1[i]) == pk[i]

    # Verify Checksum Anti-Dominance across 200 distinct forgery messages!
    anti_dom_checks = 0
    for trial in range(200):
        d2 = [(d1[i] + ((trial >> i) & 1)) % w for i in range(L1)]
        if d2 == d1:
            continue
        full2 = encode_wots(d2)
        assert any(full2[i] < full1[i] for i in range(L1 + 2))
        anti_dom_checks += 1

    # 3. XMSS 4-level (16-leaf) Binary Merkle Tree Authentication Path Verification
    H_node = lambda a, b: hashlib.sha256(a + b).digest()[:16]
    leaves = [hashlib.sha256(f"leaf-{i}".encode()).digest()[:16] for i in range(16)]
    levels = [leaves]
    while len(levels[-1]) > 1:
        prev = levels[-1]
        levels.append([H_node(prev[2 * i], prev[2 * i + 1]) for i in range(len(prev) // 2)])
    root = levels[-1][0]
    for leaf_idx in range(16):
        cur = leaves[leaf_idx]
        idx = leaf_idx
        for lvl in range(4):
            sib = levels[lvl][idx ^ 1]
            cur = H_node(sib, cur) if (idx & 1) else H_node(cur, sib)
            idx >>= 1
        assert cur == root

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "bgw_n": n,
        "bgw_t": t,
        "wots_anti_dominance_checks": anti_dom_checks,
        "xmss_merkle_leaves_verified": 16,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
