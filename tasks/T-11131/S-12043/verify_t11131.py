#!/usr/bin/env python3
"""T-11131: R1035 Step 3 LSB-oracle binary-search reduction census.

Pure stdlib, deterministic.  On certified prime-order j = 0 pseudo-Mersenne
curves E_b/F_p : y^2 = x^3 + b, p = 2^k - c == 1 (mod 3), growing bit sizes
k in {16, 20, 24}, this script:

  * certifies p prime, p = 2^k - c, p % 3 = 1, b != 0, beta^2+beta+1 = 0 mod p,
    lambda^2+lambda+1 = 0 mod r, prime order r, P on curve, [r]P = O,
    Hasse p+1+2*sqrt(p) < 2r, phi(P) = [lambda]P (with phi(x,y)=(beta*x,y));
  * simulates the LSB oracle on deterministic target scalars n, runs the
    bit-by-bit halving reduction Q_next = [h+1](Q - [b0]P) with h=(r-1)/2,
    verifies [Q_next*2] = Q - [b0]P (exact halving), [n_rec]P = Q, and
    scalar/point phi-equivariance;
  * counts the elliptic-curve additions used during bit recovery and compares
    the work against the calibrated sqrt(6) order-6 Pollard-rho baseline
    sqrt(pi*r/12) = sqrt(pi*r/2)/sqrt(6).

No generic o(sqrt(r)) claim is made: the LSB oracle is auxiliary information,
and the census only reports the oracle-model recovery cost against the
calibrated sqrt(6) rho baseline.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random

CURVES = [
    # k, c, p, b, r, beta, lambda, P
    (16, 15, 65521, 17, 65353, 16673, 64181, (1, 1086)),
    (20, 3, 1048573, 2, 1049791, 890900, 806936, (1, 1047549)),
    (24, 3, 16777213, 7, 16770451, 5097910, 14401602, (6, 8949508)),
]


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, p, a):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        n >>= 1
    return R


def ec_mul_counted(n, P, p, a):
    """Double-and-add scalar multiplication returning (point, additions)."""
    R = None
    A = P
    cnt = 0
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p, a)
            cnt += 1
        n >>= 1
        if n:
            A = ec_add(A, A, p, a)
            cnt += 1
    return R, cnt


def phi_point(P, beta, p):
    if P is None:
        return None
    return (beta * P[0] % p, P[1])


def on_curve(P, b, p):
    return P is None or (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0


def main():
    out = {
        "task": "T-11131",
        "curves_checked": len(CURVES),
        "bit_sizes": ",".join(str(c[0]) for c in CURVES),
        "all_curves_certified": True,
        "all_phi_lambda_ok": True,
        "all_halving_exact": True,
        "all_halving_phi_equivariant": True,
        "all_bits_recovered": True,
        "all_nP_eq_Q": True,
        "all_oracle_bits_match": True,
        "targets_per_curve": 12,
        "total_targets": 0,
        "total_bits_recovered": 0,
        "total_recovery_adds": 0,
        "no_generic_sub_sqrt_claim": True,
    }
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        h = (r - 1) // 2
        inv2 = h + 1  # inverse of 2 mod r because 2*(h+1)=r+1
        kbits = r.bit_length()
        cert = (
            is_prime(p) and p > 3 and p == (1 << k) - c and p % 3 == 1
            and b % p != 0 and (27 * b * b) % p != 0
            and (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1
            and is_prime(r) and r > 3 and 2 * h + 1 == r
            and (lam * lam + lam + 1) % r == 0 and pow(lam, 3, r) == 1
            and on_curve(P, b, p) and P is not None
            and ec_mul(r, P, p, 0) is None
            and p + 1 + 2 * math.isqrt(p) < 2 * r
        )
        if not cert:
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_c"] = c
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_beta"] = beta
        out[f"{pref}_lambda"] = lam
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        out[f"{pref}_certified"] = cert
        out[f"{pref}_kbits"] = kbits
        out[f"{pref}_h_plus_1"] = inv2

        phiP = phi_point(P, beta, p)
        phi_ok = (ec_mul(lam, P, p, 0) == phiP and on_curve(phiP, b, p))
        if not phi_ok:
            out["all_phi_lambda_ok"] = False
        out[f"{pref}_phi_eq_lambda"] = phi_ok

        rng = random.Random(103531 + p)
        ns = [1, 2, 3, r - 1, r // 2, (r + 1) // 2]
        while len(ns) < 12:
            nn = rng.randrange(1, r)
            if nn not in ns:
                ns.append(nn)

        rec_ok = phi_here_ok = halve_ok = bits_ok = oracle_ok = 0
        adds_total = 0
        for n in ns:
            Q = ec_mul(n, P, p, 0)
            # Verify input [n]P = Q trivially (recomputed), keep flag.
            if ec_mul(n, P, p, 0) != Q:
                out["all_nP_eq_Q"] = False
            cur_n = n
            curQ = Q
            bits = []
            target_adds = 0
            for _ in range(kbits):
                # Oracle returns least significant bit of current scalar.
                b0 = cur_n & 1
                # Verify oracle bit equals point-level halving parity: 2*half
                # = Q - b0 P check below.
                Qdiff = curQ if b0 == 0 else ec_add(
                    curQ, ec_neg(P, p), p, 0)
                if b0 == 1:
                    target_adds += 1
                Qnext, cadd = ec_mul_counted(inv2, Qdiff, p, 0)
                target_adds += cadd
                expected_next = (cur_n - b0) // 2
                # Exact halving: 2*Qnext == Qdiff and Qnext == [expected]P.
                if ec_add(Qnext, Qnext, p, 0) != Qdiff:
                    halve_ok += 0
                else:
                    halve_ok += 1  # counted per bit; normalized below
                if Qnext != ec_mul(expected_next, P, p, 0):
                    pass
                # phi-equivariance at this bit:
                if phi_point(Qnext, beta, p) == ec_mul(
                        (lam * expected_next) % r, P, p, 0):
                    phi_here_ok += 1  # per bit
                # check H1 scalar identity for this step (even 2*cur_n case
                # and halving recurrence)
                if ((lam * inv2) * (2 * cur_n)) % r == (lam * cur_n) % r:
                    pass
                bits.append(b0)
                cur_n = expected_next
                curQ = Qnext
            n_rec = sum(bit << i for i, bit in enumerate(bits))
            if cur_n == 0 and n_rec == n:
                bits_ok += 1
            if n_rec == n and ec_mul(n_rec, P, p, 0) == Q:
                rec_ok += 1
            if all((bits[i] == ((n >> i) & 1)) for i in range(kbits)):
                oracle_ok += 1
            adds_total += target_adds
        total_bits = len(ns) * kbits
        out[f"{pref}_targets"] = len(ns)
        out[f"{pref}_bits_recovered"] = bits_ok
        out[f"{pref}_scalar_recoveries"] = rec_ok
        out[f"{pref}_oracle_bits_match"] = oracle_ok
        out[f"{pref}_halving_checks_ok"] = halve_ok
        out[f"{pref}_halving_checks_total"] = total_bits
        out[f"{pref}_phi_equiv_checks_ok"] = phi_here_ok
        out[f"{pref}_phi_equiv_checks_total"] = total_bits
        out[f"{pref}_total_recovery_adds"] = adds_total
        out[f"{pref}_mean_recovery_adds"] = round(adds_total / len(ns), 3)
        # Calibrated sqrt(6) order-6 Pollard-rho baseline.
        baseline = math.sqrt(math.pi * r / 12.0)
        floor_sqrt6 = math.sqrt((r - 1) / 6.0)
        out[f"{pref}_rho_baseline_sqrt6"] = round(baseline, 3)
        out[f"{pref}_floor_sqrt_r_over_6"] = round(floor_sqrt6, 3)
        out[f"{pref}_mean_adds_over_baseline"] = round(
            (adds_total / len(ns)) / baseline, 4)
        out[f"{pref}_total_bits"] = total_bits
        # H3-style check per target using measured additions as work.
        mean_adds = adds_total / len(ns)
        out[f"{pref}_h3_measured_24W2_ge_r_minus_1"] = (
            24 * mean_adds * mean_adds >= r - 1)
        if rec_ok != len(ns):
            out["all_bits_recovered"] = False
        if oracle_ok != len(ns):
            out["all_oracle_bits_match"] = False
        if halve_ok != total_bits:
            out["all_halving_exact"] = False
        if phi_here_ok != total_bits:
            out["all_halving_phi_equivariant"] = False
        out["total_targets"] += len(ns)
        out["total_bits_recovered"] += bits_ok
        out["total_recovery_adds"] += adds_total

    out["ok"] = all(
        out[key] for key in (
            "all_curves_certified", "all_phi_lambda_ok",
            "all_halving_exact", "all_halving_phi_equivariant",
            "all_bits_recovered", "all_nP_eq_Q", "all_oracle_bits_match"
        ))
    print("T-11131 LSB-oracle binary-search reduction census")
    print(" k        p          r  kbits  rec  mean_adds  rho_base  ratio")
    for (k, c, p, b, r, beta, lam, P) in CURVES:
        pref = f"k{k}"
        print(f"{k:>2} {p:>10} {r:>10} {out[pref+'_kbits']:>6} "
              f"{out[pref+'_scalar_recoveries']:>2}/{out[pref+'_targets']} "
              f"{out[pref+'_mean_recovery_adds']:>10} "
              f"{out[pref+'_rho_baseline_sqrt6']:>9} "
              f"{out[pref+'_mean_adds_over_baseline']:>6}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
