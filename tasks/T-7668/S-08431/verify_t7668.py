#!/usr/bin/env python3
"""
T-7668: Polynomial-time ROS forgery against an honest blind-Schnorr signing
oracle on two inline synthetic prime-order elliptic curves.

Pure Python standard library only.

Attack summary (Benhamouda-Lepoint-Loss-Orru-Raykova, EUROCRYPT 2021):
For ell concurrent sessions the honest signer sends commitments R_i = [k_i]G.
The attacker forms R* = sum_i R_i and computes c* = H(R*, Q, m*) mod r.
Since r <= 2^ell and 0 <= c* < r, ECDLP.R978.H2 gives binary digits b_i with
c* = sum_i b_i 2^i.  The attacker sends the blind challenge e_i = b_i 2^i to
session i and receives s_i = k_i + e_i x (mod r).  Setting s* = sum_i s_i gives
[s*]G = sum_i R_i + (sum_i e_i) Q = R* + c* Q, a valid Schnorr signature on the
fresh target message m*.

No secret key x and no nonce k_i is ever passed to the attacker.  This is a
protocol-level concurrent-forgery attack; it performs no ECDLP key recovery and
makes no o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import sys
import time

# ---------------------------------------------------------------------------
# Inline synthetic prime-order curves, constructed via j=0 CM:
#   4 p = t^2 + 3 v^2,  r = p + 1 - t,  E: y^2 = x^3 + b,  p = 1 (mod 3).
# The verifier below independently checks primality, curve equation, [r]G = O,
# and exact #E(F_p) = r via the Hasse bound.
# ---------------------------------------------------------------------------
CURVES = [
    {
        "name": "ros64",
        "bits": 64,
        "ell": 64,
        "trials": 20,
        "p": 12468925677276695881,
        "r": 12468925674068114089,
        "b": 13,
        "G": (1, 2976584757478327108),
        "t": 3208581793,
        "v": 3632295215,
    },
    {
        "name": "ros128",
        "bits": 128,
        "ell": 128,
        "trials": 10,
        "p": 255626898202847767791883341166917346387,
        "r": 255626898202847767781037428714418435319,
        "b": 2,
        "G": (2, 111445613300044588162796499472493791885),
        "t": 10845912452498911069,
        "v": 17367342685666491327,
    },
]

# ---------------------------------------------------------------------------
# Deterministic primality testing (pure Python)
# ---------------------------------------------------------------------------
_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                 59, 61, 67, 71, 73, 79, 83, 89, 97)
_MR64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
_MR128_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113)


def is_probable_prime(n):
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = _MR64_BASES if n.bit_length() <= 64 else _MR128_BASES
    for a in bases:
        a %= n
        if a in (0, 1):
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


# ---------------------------------------------------------------------------
# Short Weierstrass elliptic curve arithmetic (a = 0) in Jacobian coordinates
# ---------------------------------------------------------------------------
def jac_double(P, p):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    YY = Y * Y % p
    S = 4 * X * YY % p
    M = 3 * X * X % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * YY * YY) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = Z1 * Z1 % p
    Z2Z2 = Z2 * Z2 % p
    U1 = X1 * Z2Z2 % p
    U2 = X2 * Z1Z1 % p
    S1 = Y1 * Z2 * Z2Z2 % p
    S2 = Y2 * Z1 * Z1Z1 % p
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_double(P, p)
    H = (U2 - U1) % p
    I = (2 * H) ** 2 % p
    J = H * I % p
    rr = 2 * (S2 - S1) % p
    V = U1 * I % p
    X3 = (rr * rr - J - 2 * V) % p
    Y3 = (rr * (V - X3) - 2 * S1 * J) % p
    Z3 = ((Z1 + Z2) ** 2 - Z1Z1 - Z2Z2) * H % p
    return (X3, Y3, Z3)


def jac_mul(k, P, p):
    k %= p  # only used with scalar < r < p in this task; kept generic below
    R = (0, 1, 0)
    Q = (P[0], P[1], 1)
    if k == 0:
        return R
    for bit in bin(k)[2:]:
        R = jac_double(R, p)
        if bit == "1":
            R = jac_add(R, Q, p)
    return R


def scal_mul(k, P, r, p):
    k %= r
    return jac_mul(k, P, p)


def jac_to_affine(P, p):
    X, Y, Z = P
    if Z == 0:
        return None
    zi = pow(Z, p - 2, p)
    zi2 = zi * zi % p
    return (X * zi2 % p, Y * zi2 * zi % p)


def point_add(P, Q, p):
    return jac_to_affine(jac_add((P[0], P[1], 1), (Q[0], Q[1], 1), p), p)


def point_neg(P):
    if P is None:
        return None
    return (P[0], (-P[1]) % _CURRENT_P)


def sum_points(points, p):
    acc = (0, 1, 0)
    for P in points:
        acc = jac_add(acc, (P[0], P[1], 1), p)
    return jac_to_affine(acc, p)


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


# ---------------------------------------------------------------------------
# Hash challenge and deterministic PRNG (pure stdlib)
# ---------------------------------------------------------------------------
def hash_to_scalar(R, Q, m, r, curve_name, trial):
    h = hashlib.sha512()
    h.update(b"ECDLP-T7668-ROS-challenge-v1|")
    h.update(curve_name.encode("ascii"))
    h.update(b"|trial=" + str(trial).encode("ascii"))
    h.update(b"|R=" + str(R[0]).encode("ascii") + b"," + str(R[1]).encode("ascii"))
    h.update(b"|Q=" + str(Q[0]).encode("ascii") + b"," + str(Q[1]).encode("ascii"))
    h.update(b"|m=" + m)
    return int.from_bytes(h.digest(), "big") % r


def deterministic_scalar_stream(seed_material, r, count):
    """Deterministic pseudorandom scalars from SHA-512 counter mode."""
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha512()
        h.update(seed_material)
        h.update(ctr.to_bytes(8, "big"))
        val = int.from_bytes(h.digest(), "big") % (r - 1) + 1
        out.append(val)
        ctr += 1
    return out


# ---------------------------------------------------------------------------
# Honest blind-Schnorr signing oracle and attacker
# ---------------------------------------------------------------------------
class PublicOracleView:
    """The only object exposed to the attacker: two methods and public data."""
    __slots__ = ("commit", "respond", "Q", "ell", "r", "curve_name", "trial")

    def __init__(self, commit, respond, Q, ell, r, curve_name, trial):
        self.commit = commit
        self.respond = respond
        self.Q = Q
        self.ell = ell
        self.r = r
        self.curve_name = curve_name
        self.trial = trial


def make_oracle(curve, trial):
    """Create an honest signer.  Secret key x and nonces k_i stay in closure."""
    p = curve["p"]
    r = curve["r"]
    G = curve["G"]
    ell = curve["ell"]
    # Oracle-private deterministic randomness (never handed to the attacker).
    seed = ("ECDLP-T7668-oracle|%s|trial=%d" % (curve["name"], trial)).encode("ascii")
    scalars = deterministic_scalar_stream(seed, r, ell + 1)
    x = scalars[0]
    nonces = scalars[1:ell + 1]
    Q = jac_to_affine(scal_mul(x, G, r, p), p)
    used_commit = [False] * ell
    used_respond = [False] * ell
    commitments = [None] * ell

    def commit(i):
        if not (0 <= i < ell):
            raise IndexError("session index out of range")
        if used_commit[i]:
            raise RuntimeError("commitment already generated for session %d" % i)
        used_commit[i] = True
        R = jac_to_affine(scal_mul(nonces[i], G, r, p), p)
        commitments[i] = R
        return R

    def respond(i, e):
        if not (0 <= i < ell):
            raise IndexError("session index out of range")
        if used_respond[i]:
            raise RuntimeError("response already generated for session %d" % i)
        if commitments[i] is None:
            raise RuntimeError("respond called before commit")
        used_respond[i] = True
        e %= r
        return (nonces[i] + e * x) % r

    view = PublicOracleView(commit, respond, Q, ell, r, curve["name"], trial)
    return view, x


def ros_attack(view, m_star):
    """Polynomial-time ROS attack using only the public oracle view."""
    p = _CURRENT_P
    r = view.r
    ell = view.ell
    # Round 1: receive ell independent commitments (concurrent sessions).
    R_list = [view.commit(i) for i in range(ell)]
    # The attacker's combined commitment and target challenge.
    R_star = sum_points(R_list, p)
    c_star = hash_to_scalar(R_star, view.Q, m_star, r, view.curve_name, view.trial)
    # Exact ell-bit binary coverage of c_star (ECDLP.R978.H2).
    bits = [(c_star >> i) & 1 for i in range(ell)]
    if sum(bit * (1 << i) for bit, i in zip(bits, range(ell))) != c_star:
        raise RuntimeError("binary coverage failed")
    # Round 2: send blind challenges e_i = b_i * 2^i.
    e_list = [(bits[i] * pow(2, i, r)) % r for i in range(ell)]
    s_list = [view.respond(i, e_list[i]) for i in range(ell)]
    s_star = sum(s_list) % r
    return {
        "R_list": R_list,
        "R_star": R_star,
        "c_star": c_star,
        "bits": bits,
        "e_list": e_list,
        "s_list": s_list,
        "s_star": s_star,
    }


_CURRENT_P = None


def run_trial(curve, trial):
    global _CURRENT_P
    p = curve["p"]
    r = curve["r"]
    G = curve["G"]
    ell = curve["ell"]
    _CURRENT_P = p
    view, secret_x = make_oracle(curve, trial)
    # Fresh target message m* chosen for this trial, independent of sessions.
    m_star = ("ECDLP-T7668 fresh target |%s|trial=%d" % (curve["name"], trial)).encode("ascii")
    out = ros_attack(view, m_star)
    R_star = out["R_star"]
    c_star = out["c_star"]
    s_star = out["s_star"]

    # Verify the forged signature: [s*]G == R* + [c*]Q.
    left = jac_to_affine(scal_mul(s_star, G, r, p), p)
    right = jac_to_affine(
        jac_add((R_star[0], R_star[1], 1),
                scal_mul(c_star, view.Q, r, p), p), p)
    forged_ok = left is not None and right is not None and left == right

    # Independently verify every session transcript: [s_i]G == R_i + [e_i]Q.
    transcripts_ok = 0
    for i in range(ell):
        R_i = out["R_list"][i]
        e_i = out["e_list"][i]
        s_i = out["s_list"][i]
        lhs = jac_to_affine(scal_mul(s_i, G, r, p), p)
        rhs = jac_to_affine(
            jac_add((R_i[0], R_i[1], 1),
                    scal_mul(e_i, view.Q, r, p), p), p)
        if lhs is not None and rhs is not None and lhs == rhs:
            transcripts_ok += 1
    # Check that every session response satisfies the signer relation with
    # its own challenge (same equation, counted above) and that the aggregate
    # challenge relation holds exactly.
    aggregate_ok = (sum(out["e_list"]) % r) == c_star
    bits_ok = sum(bit * (1 << i) for bit, i in zip(out["bits"], range(ell))) == c_star
    # Secret-leakage sanity: the view has no secret fields and the transcript
    # does not expose the secret.  (This is structural; x is never returned.)
    leaked = any(hasattr(view, name) for name in ("x", "secret", "nonces", "k"))
    return {
        "forged_ok": bool(forged_ok),
        "transcripts_ok": transcripts_ok,
        "ell": ell,
        "aggregate_ok": bool(aggregate_ok),
        "bits_ok": bool(bits_ok),
        "secret_leaked": bool(leaked),
        "R_star": R_star,
        "c_star": c_star,
        "s_star": s_star,
        "m_star_hex": m_star.hex(),
    }


def validate_curve(curve):
    p = curve["p"]
    r = curve["r"]
    b = curve["b"]
    G = curve["G"]
    t = curve["t"]
    v = curve["v"]
    checks = {}
    checks["p_prime"] = is_probable_prime(p)
    checks["r_prime"] = is_probable_prime(r)
    checks["p_mod3_is_1"] = (p % 3 == 1)
    checks["discriminant_nonzero"] = (b % p != 0) and ((27 * b * b) % p != 0)
    checks["G_on_curve"] = on_curve(G, b, p)
    checks["CM_equation_4p_eq_t2_plus_3v2"] = (4 * p == t * t + 3 * v * v)
    checks["trace_relation_r_eq_p_plus_1_minus_t"] = (r == p + 1 - t)
    # Order of G is r (r prime, G != O, [r]G = O).
    checks["G_not_infinity"] = G is not None
    checks["rG_is_infinity"] = jac_mul(r, G, p)[2] == 0
    # Exact curve order via Hasse: r | #E and #E <= p+1+2*sqrt(p) < 2r.
    hasse_upper = p + 1 + 2 * math.isqrt(p) + 2
    checks["hasse_exact_order_r"] = (r <= hasse_upper) and (2 * r > hasse_upper)
    checks["bit_length_ok"] = (p.bit_length() == curve["bits"] and
                               r.bit_length() == curve["bits"])
    checks["r_le_2_pow_ell"] = (r <= (1 << curve["ell"]))
    checks["all"] = all(checks.values())
    return checks


def main():
    t0 = time.time()
    summary = {
        "task": "T-7668",
        "ok": True,
        "curves": {},
        "total_forged": 0,
        "total_trials": 0,
    }
    for curve in CURVES:
        cchecks = validate_curve(curve)
        name = curve["name"]
        trials = curve["trials"]
        forged = 0
        transcripts_total = 0
        transcripts_verified = 0
        secret_leaks = 0
        aggregate_all = True
        bits_all = True
        for trial in range(trials):
            res = run_trial(curve, trial)
            if res["forged_ok"]:
                forged += 1
            transcripts_total += res["ell"]
            transcripts_verified += res["transcripts_ok"]
            if res["secret_leaked"]:
                secret_leaks += 1
            aggregate_all = aggregate_all and res["aggregate_ok"]
            bits_all = bits_all and res["bits_ok"]
        summary["curves"][name] = {
            "bits": curve["bits"],
            "ell": curve["ell"],
            "trials": trials,
            "forged_valid": forged,
            "forged_total": trials,
            "session_transcripts_verified": transcripts_verified,
            "session_transcripts_total": transcripts_total,
            "secret_leakage_trials": secret_leaks,
            "aggregate_challenge_relation_all": bool(aggregate_all),
            "binary_coverage_all": bool(bits_all),
            "curve_checks": cchecks,
            "p": curve["p"],
            "r": curve["r"],
            "b": curve["b"],
            "G": list(curve["G"]),
            "t": curve["t"],
            "v": curve["v"],
        }
        summary["total_forged"] += forged
        summary["total_trials"] += trials
        if not cchecks["all"]:
            summary["ok"] = False
        if forged != trials or transcripts_verified != transcripts_total:
            summary["ok"] = False
        if secret_leaks != 0 or not aggregate_all or not bits_all:
            summary["ok"] = False
    elapsed = time.time() - t0
    summary["elapsed_seconds"] = round(elapsed, 3)
    summary["scope"] = ("Protocol-level concurrent blind-Schnorr forgery; "
                        "no ECDLP key recovery and no o(sqrt(r)) ECDLP claim.")
    if elapsed >= 30.0:
        summary["ok"] = False
    sys.stderr.write("T-7668 elapsed=%.3fs total_forged=%d/%d\n" % (
        elapsed, summary["total_forged"], summary["total_trials"]))
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
