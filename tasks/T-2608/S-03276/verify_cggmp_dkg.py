#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for CGGMPMtAAndPedersenDKG (Library #63)."""
import json
import random
import time

# secp256k1 (j = 0, y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, pt):
    k %= N
    res, cur = None, pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122163)
    G = (GX, GY)
    H = ec_mul(0x123456789ABCDEF, G)

    # 1. CGGMP21 5-party all-pairs MtA threshold ECDSA signing on secp256k1
    n_parties = 5
    xs = [rng.randrange(1, N) for _ in range(n_parties)]
    ks = [rng.randrange(1, N) for _ in range(n_parties)]
    gs = [rng.randrange(1, N) for _ in range(n_parties)]

    # All-pairs MtA for k*gamma -> delta_i and k*x -> sigma_i
    def run_all_pairs_mta(a, b):
        alpha = [[0] * n_parties for _ in range(n_parties)]
        beta = [[0] * n_parties for _ in range(n_parties)]
        for i in range(n_parties):
            for j in range(n_parties):
                if i != j:
                    bp = rng.randrange(1, N)
                    beta[i][j] = bp
                    alpha[i][j] = (a[i] * b[j] - bp) % N
                    assert (alpha[i][j] + beta[i][j]) % N == (a[i] * b[j]) % N
        shares = [
            (a[i] * b[i] + sum(alpha[i][j] for j in range(n_parties) if j != i)
             + sum(beta[j][i] for j in range(n_parties) if j != i)) % N
            for i in range(n_parties)
        ]
        assert sum(shares) % N == (sum(a) * sum(b)) % N
        return shares

    deltas = run_all_pairs_mta(ks, gs)
    sigmas = run_all_pairs_mta(ks, xs)

    Q = None
    Gamma = None
    for i in range(n_parties):
        Q = ec_add(Q, ec_mul(xs[i], G))
        Gamma = ec_add(Gamma, ec_mul(gs[i], G))
    assert Q == ec_mul(sum(xs) % N, G)

    delta_sum = sum(deltas) % N
    R = ec_mul(pow(delta_sum, -1, N), Gamma)
    k_sum = sum(ks) % N
    assert R == ec_mul(pow(k_sum, -1, N), G)

    r_sig = R[0] % N
    h_msg = rng.randrange(1, N)
    s_shares = [(h_msg * ks[i] + r_sig * sigmas[i]) % N for i in range(n_parties)]
    s_sig = sum(s_shares) % N
    s_inv = pow(s_sig, -1, N)
    assert ec_mul(s_sig, R) == ec_add(ec_mul(h_msg, G), ec_mul(r_sig, Q))
    assert ec_add(ec_mul((s_inv * h_msg) % N, G), ec_mul((s_inv * r_sig) % N, Q)) == R

    # 2. Pedersen / GJKR (3-of-5) DKG verifiable share checks & Lagrange reconstruction on secp256k1
    t_thresh = 3
    qual = [0, 1, 2, 3, 4]
    a_polys = [[rng.randrange(1, N) for _ in range(t_thresh)] for _ in qual]
    b_polys = [[rng.randrange(1, N) for _ in range(t_thresh)] for _ in qual]
    commits = [[ec_add(ec_mul(a_polys[i][k], G), ec_mul(b_polys[i][k], H)) for k in range(t_thresh)] for i in qual]

    # Check Pedersen-VSS equation for every dealer i and party x_j = j + 1
    eval_pts = [1, 2, 3, 4, 5]
    for i in qual:
        for xj in eval_pts:
            sj = sum(a_polys[i][k] * pow(xj, k, N) for k in range(t_thresh)) % N
            spj = sum(b_polys[i][k] * pow(xj, k, N) for k in range(t_thresh)) % N
            lhs = ec_add(ec_mul(sj, G), ec_mul(spj, H))
            rhs = None
            for k in range(t_thresh):
                rhs = ec_add(rhs, ec_mul(pow(xj, k, N), commits[i][k]))
            assert lhs == rhs

    # Reconstruct joint secret & joint public key from 3-subset {2, 4, 5}
    subset = [2, 4, 5]
    lams = []
    for idx, xj in enumerate(subset):
        num, den = 1, 1
        for idx2, xm in enumerate(subset):
            if idx2 != idx:
                num = (num * (-xm)) % N
                den = (den * (xj - xm)) % N
        lams.append((num * pow(den, -1, N)) % N)
    # Verify Vandermonde identities
    for k in range(t_thresh):
        vsum = sum(lams[j] * pow(subset[j], k, N) for j in range(t_thresh)) % N
        assert vsum == (1 if k == 0 else 0)

    joint_shares = [
        sum(sum(a_polys[i][k] * pow(xj, k, N) for k in range(t_thresh)) for i in qual) % N
        for xj in subset
    ]
    rec_secret = sum(lams[j] * joint_shares[j] for j in range(t_thresh)) % N
    true_secret = sum(a_polys[i][0] for i in qual) % N
    assert rec_secret == true_secret

    rec_pk = None
    for j in range(t_thresh):
        rec_pk = ec_add(rec_pk, ec_mul(lams[j], ec_mul(joint_shares[j], G)))
    true_pk = None
    for i in qual:
        true_pk = ec_add(true_pk, ec_mul(a_polys[i][0], G))
    assert rec_pk == true_pk == ec_mul(true_secret, G)

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "curve": "secp256k1 (j=0)",
        "cggmp_parties": n_parties,
        "cggmp_ecdsa_verified": True,
        "dkg_threshold": t_thresh,
        "dkg_vss_checks": len(qual) * len(eval_pts),
        "dkg_joint_pk_verified": rec_pk == true_pk,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
