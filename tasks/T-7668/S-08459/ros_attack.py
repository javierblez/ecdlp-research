#!/usr/bin/env python3
"""T-7668: polynomial-time ROS blind-Schnorr forgery experiment (pure stdlib).

The attacker code only receives the public group/key plus commitment and
response closures from an honest blind-Schnorr signing oracle; the oracle's
secret key and nonce state stay inside the closure and are never exposed to
the attacker.  No timing values are included in ECDLP_RESULT_JSON.
"""

import hashlib
import json
import time


def is_prime_mr(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


class RNG:
    def __init__(self, seed):
        self.s = seed & ((1 << 256) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 256) - 1)
        return self.s

    def randrange(self, n):
        return self.next() % n


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p, a)
        k >>= 1
        if k:
            base = ec_add(base, base, p, a)
    return R


def ec_sum(scalars, points, p, a):
    R = None
    for k, P in zip(scalars, points):
        if k != 0:
            R = ec_add(R, ec_mul(k, P, p, a), p, a)
    return R


def schorr_hash(R, msg, r):
    data = f"{R[0]}:{R[1]}:{msg}".encode()
    return int.from_bytes(hashlib.sha256(data).digest(), "big") % r


def make_honest_blind_schnorr_oracle(p, a, G, r, secret_x, nonce_seed):
    """Return public Q and (commit, respond) closures; secret stays captured."""
    Q = ec_mul(secret_x, G, p, a)
    nonce_rng = RNG(nonce_seed)
    nonces = {}

    def commit(session_id):
        k = 1 + nonce_rng.randrange(r - 1)
        R = ec_mul(k, G, p, a)
        nonces[session_id] = k
        return R

    def respond(session_id, challenge):
        k = nonces.pop(session_id)
        return (k + (challenge % r) * secret_x) % r

    return Q, commit, respond


def ros_attack(commit, respond, Q, G, p, a, r, ell, target_msg, attacker_seed):
    """ROS attack using only public oracle interfaces; returns signature statistics."""
    ell_bits = ell
    assert r <= 1 << ell_bits
    rng = RNG(attacker_seed)
    # 1. Open ell concurrent signing sessions and collect honest commitments R_i.
    R = [commit(i) for i in range(ell)]
    # 2. Choose challenge pairs c_{i,0}, c_{i,1} with nonzero differences.
    c0 = []
    delta = []
    c1 = []
    for _ in range(ell):
        base = rng.randrange(r)
        diff = 1 + rng.randrange(r - 1)
        c0.append(base)
        delta.append(diff)
        c1.append((base + diff) % r)
    # 3. ROS weights rho_i = (c_{i,1}-c_{i,0})^-1 * 2^i mod r.
    rho = []
    pow2 = 1
    for i in range(ell):
        inv = pow(delta[i], -1, r)
        rho.append((inv * pow2) % r)
        pow2 = (pow2 * 2) % r
    # 4. R* = sum_i rho_i R_i and fresh target challenge c* = H(R* || m*).
    Rstar = ec_sum(rho, R, p, a)
    assert Rstar is not None
    cstar = schorr_hash(Rstar, target_msg, r)
    # 5. T = c* - sum_i rho_i c_{i,0} mod r; binary coverage gives bits b.
    weighted_c0 = sum((rho[i] * c0[i]) % r for i in range(ell)) % r
    T = (cstar - weighted_c0) % r
    assert 0 <= T < r
    bits = [(T >> i) & 1 for i in range(ell)]
    reconstructed = sum(bits[i] * (1 << i) for i in range(ell))
    assert reconstructed == T
    # 6. Send selected challenges c_{i,b_i} to the honest oracle and get s_i.
    challenges = [c1[i] if bits[i] else c0[i] for i in range(ell)]
    s = [respond(i, challenges[i]) for i in range(ell)]
    # 7. Combine responses s* = sum_i rho_i s_i mod r.
    sstar = sum((rho[i] * s[i]) % r for i in range(ell)) % r
    # 8. Verify final forged signature and every session transcript.
    lhs = ec_mul(sstar, G, p, a)
    rhs = ec_add(Rstar, ec_mul(cstar, Q, p, a), p, a)
    forged_ok = lhs == rhs
    sessions_ok = True
    for i in range(ell):
        sl = ec_mul(s[i], G, p, a)
        sr = ec_add(R[i], ec_mul(challenges[i], Q, p, a), p, a)
        if sl != sr:
            sessions_ok = False
            break
    return forged_ok, sessions_ok, ell, T, reconstructed


def main():
    start = time.perf_counter()
    curves = [
        {
            "bits": 64,
            "ell": 64,
            "trials": 20,
            "p": 18446744073709551163,   # 2^64 - 453
            "r": 18446744066322874501,
            "a": 0,
            "b": 2,
            "G": (2, 16929852090725970766),
            "seed_base": 0x76680001,
        },
        {
            "bits": 128,
            "ell": 128,
            "trials": 10,
            "p": 340282366920938463463374607431768174487,  # 2^128 - 36969
            "r": 340282366920938463434519864613792909979,
            "a": 0,
            "b": 3,
            "G": (1, 2),
            "seed_base": 0x76680002,
        },
    ]
    violations = 0
    curves_certified = 0
    forged_total = 0
    forged_64 = 0
    forged_128 = 0
    sessions_total = 0
    sessions_valid_total = 0
    binary_checks = 0
    total_trials = 0
    all_forged_verified = True
    all_sessions_valid = True
    all_curves_ok = True
    for cidx, cv in enumerate(curves):
        p, r, a, b, G = cv["p"], cv["r"], cv["a"], cv["b"], cv["G"]
        p_prime = is_prime_mr(p)
        r_prime = is_prime_mr(r)
        disc_ok = ((4 * a * a * a + 27 * b * b) % p) != 0
        G_ok = (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        rG_zero = ec_mul(r, G, p, a) is None
        r_le_pow = r <= (1 << cv["ell"])
        curve_ok = p_prime and r_prime and disc_ok and G_ok and rG_zero and r_le_pow
        all_curves_ok &= curve_ok
        if not curve_ok:
            violations += 1
        else:
            curves_certified += 1
        print(
            f"CURVE bits={cv['bits']} p={p} r={r} p_prime={p_prime} r_prime={r_prime} "
            f"disc={disc_ok} G_on_curve={G_ok} [r]G=O={rG_zero} r<=2^ell={r_le_pow}"
        )
        for t in range(cv["trials"]):
            seed_trial = cv["seed_base"] + 10000 * cidx + t
            # Honest signer secret and nonces are generated inside the signer;
            # only Q and the commit/respond closures leave the signer.
            secret_x = 1 + RNG(seed_trial ^ 0x5EED1234).randrange(r - 1)
            nonce_seed = seed_trial ^ 0xA5A5F00D
            Q, commit, respond = make_honest_blind_schnorr_oracle(
                p, a, G, r, secret_x, nonce_seed
            )
            target_msg = f"T7668-fresh-target-bits{cv['bits']}-trial{t}"
            attacker_seed = seed_trial ^ 0x13579BDF
            forged_ok, sessions_ok, ell_used, T_val, recon = ros_attack(
                commit, respond, Q, G, p, a, r, cv["ell"], target_msg, attacker_seed
            )
            total_trials += 1
            sessions_total += ell_used
            binary_checks += 1
            if recon != T_val:
                violations += 1
            if sessions_ok:
                sessions_valid_total += ell_used
            else:
                all_sessions_valid = False
                violations += 1
            if forged_ok:
                forged_total += 1
                if cv["bits"] == 64:
                    forged_64 += 1
                else:
                    forged_128 += 1
            else:
                all_forged_verified = False
                violations += 1
            print(
                f"TRIAL bits={cv['bits']} ell={cv['ell']} trial={t} seed={seed_trial} "
                f"T={T_val} forged_ok={forged_ok} sessions_ok={sessions_ok} "
                f"sessions={ell_used}"
            )
    elapsed = time.perf_counter() - start
    ok = (
        violations == 0
        and curves_certified == len(curves)
        and forged_64 == 20
        and forged_128 == 10
        and forged_total == 30
        and sessions_valid_total == sessions_total
        and all_forged_verified
        and all_sessions_valid
        and all_curves_ok
    )
    result = {
        "ok": ok,
        "violations": violations,
        "curves_checked": len(curves),
        "curves_certified": curves_certified,
        "total_trials": total_trials,
        "trials_64": 20,
        "trials_128": 10,
        "forged_64": forged_64,
        "forged_128": forged_128,
        "forged_total": forged_total,
        "all_forged_verified": all_forged_verified,
        "sessions_checked": sessions_total,
        "sessions_valid": sessions_valid_total,
        "all_session_transcripts_valid": all_sessions_valid,
        "binary_coverage_checks": binary_checks,
        "secret_key_leakage_into_attacker": 0,
        "experiment_only_no_ecdlp_key_recovery_claim": True,
        "named_curve_parameters_used": False,
    }
    print(f"TOTAL_LOCAL_WALL_SECONDS: {elapsed:.3f}")
    print(
        "LABEL: protocol-level concurrent blind-Schnorr forgery only; "
        "not ECDLP key recovery and no o(sqrt(r)) ECDLP claim."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
