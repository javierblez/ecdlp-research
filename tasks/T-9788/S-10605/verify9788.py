#!/usr/bin/env python3
"""T-9788: Legendre symbol of reduced 4-division polynomial psi4tilde(x(kP))
conditioned on k mod 4, exact enumeration on 4 specified prime-order curves.
Pure Python stdlib. Deterministic, no randomness."""
import json, math

CURVES = [(4001, 1, 27, 4019), (8009, 1, 77, 7919),
          (12007, 1, 28, 12043), (16001, 1, 26, 15859)]  # p, a, b, r

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = add(R, P, p, a)
        P = add(P, P, p, a); k >>= 1
    return R

def psi4tilde(x, p, a, b):
    return (2*x**6 + 10*a*x**4 + 40*b*x**3 - 10*a*a*x*x
            - 8*a*b*x - 2*a**3 - 16*b*b) % p

def main():
    out = []
    for (p, a, b, r) in CURVES:
        assert is_prime(p) and is_prime(r)
        assert (4*a**3 + 27*b*b) % p != 0
        # deterministic base point: smallest x>=0, 0<y<p/2
        P = None
        for x in range(p):
            rhs = (x**3 + a*x + b) % p
            y = pow(rhs, (p + 1)//4, p) if p % 4 == 3 else None
            if y is None:  # generic sqrt search (small p)
                y = next((t for t in range(1, p//2) if t*t % p == rhs), None)
            if y and y*y % p == rhs:
                if y > p//2: y = p - y
                if 0 < y < p/2:
                    P = (x, y); break
        assert P is not None
        # exact order r: r prime, P != O, rP = O
        assert mul(r, P, p, a) is None
        sums = {0: 0, 1: 0, 2: 0, 3: 0}; ns = {0: 0, 1: 0, 2: 0, 3: 0}
        zeros = 0; Q = None
        for k in range(1, r):
            Q = add(Q, P, p, a)
            assert Q is not None
            v = psi4tilde(Q[0], p, a, b)
            if v == 0: zeros += 1; continue
            chi = 1 if pow(v, (p-1)//2, p) == 1 else -1
            sums[k % 4] += chi; ns[k % 4] += 1
        assert add(Q, P, p, a) is None  # rP = O via walk
        mu = {c: sums[c]/ns[c] for c in range(4)}
        n0, nnz = ns[0], ns[1]+ns[2]+ns[3]
        mu0 = mu[0]; munz = (sums[1]+sums[2]+sums[3])/nnz
        z = (mu0 - munz) / math.sqrt(1/n0 + 1/nnz)
        rec = {"p": p, "a": a, "b": b, "r": r, "P": list(P),
               "psi4_zeros": zeros, "n": {str(c): ns[c] for c in range(4)},
               "sums": {str(c): sums[c] for c in range(4)},
               "mu_per_residue": {str(c): mu[c] for c in range(4)},
               "mu0": mu0, "mu_nonzero": munz, "n0": n0, "n_nonzero": nnz,
               "z": z, "abs_z_gt_3": abs(z) > 3}
        out.append(rec)
        print(f"p={p} b={b} r={r} P={P} zeros={zeros} "
              f"mu0={mu0:.6f} mu_nz={munz:.6f} z={z:.4f} "
              f"mu_res={[round(mu[c],6) for c in range(4)]}")
    hits = sum(1 for rec in out if rec["abs_z_gt_3"])
    verdict = "supports" if hits >= 3 else "refutes"
    print(f"curves with |z|>3: {hits}/4 -> hypothesis {verdict} (3-of-4 threshold)")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": True, "outcome": verdict, "hits": hits, "curves": out}))

if __name__ == "__main__":
    main()
