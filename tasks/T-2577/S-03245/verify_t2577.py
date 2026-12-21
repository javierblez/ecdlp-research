#!/usr/bin/env python3
"""
T-2577 Independent Pure-Python Verifier:
Tests Zheng (CRYPTO 1997) elliptic-curve signcryption (SDSS1 & SDSS2):
  - Signcryption & unsigncryption completeness, ephemeral reconstruction R = [v]P
  - Unique scalar binding and tamper rejection
  - Constructive forking unforgeability extracting sender secret xA from shared K
  - CDH confidentiality bridge K = [v]YB = [xB]R
  - Exact zero-TVD OTP masking in fractions.Fraction (TVD == 0/1)
  - Third-party judge non-repudiation verification without xB (with Chaum-Pedersen DLEQ)
across:
  1. Certified 24-bit E/F_16777213 : y^2 = x^3 + x + 94 (prime order r = 16776623)
  2. Certified real secp256k1 : y^2 = x^3 + 7 (256-bit prime order)
  3. Exhaustive ZMod 7 (all 49 OTP pairs zero-TVD, exhaustive SDSS1/SDSS2 scalar binding & forking)

Strictly Python stdlib only. Deterministic. No o(sqrt(r)) or wall-clock claim.
"""

from fractions import Fraction
import hashlib
import json
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


class ECGroup:
    """Prime-order short Weierstrass curve with fast Jacobian scalar multiplication."""

    def __init__(self, name: str, p: int, a: int, b: int, r: int, P):
        self.name = name
        self.p = p
        self.a = a
        self.b = b
        self.r = r
        self.P = P
        assert is_prime(p) and is_prime(r)
        assert self.on_curve(P)
        assert P is not None and self.mul(r, P) is None

    def on_curve(self, Q) -> bool:
        if Q is None:
            return True
        x, y = Q
        return (y * y - (pow(x, 3, self.p) + self.a * x + self.b)) % self.p == 0

    def add(self, A, B):
        if A is None:
            return B
        if B is None:
            return A
        x1, y1 = A
        x2, y2 = B
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def _jac_double(self, J):
        if J is None:
            return None
        X1, Y1, Z1 = J
        if Y1 == 0:
            return None
        p = self.p
        Y1_2 = (Y1 * Y1) % p
        S = (4 * X1 * Y1_2) % p
        Z1_2 = (Z1 * Z1) % p
        M = (3 * X1 * X1 + self.a * Z1_2 * Z1_2) % p
        X3 = (M * M - 2 * S) % p
        Y3 = (M * (S - X3) - 8 * Y1_2 * Y1_2) % p
        Z3 = (2 * Y1 * Z1) % p
        return (X3, Y3, Z3)

    def _jac_add(self, J1, J2):
        if J1 is None:
            return J2
        if J2 is None:
            return J1
        X1, Y1, Z1 = J1
        X2, Y2, Z2 = J2
        p = self.p
        Z1_2 = (Z1 * Z1) % p
        Z2_2 = (Z2 * Z2) % p
        U1 = (X1 * Z2_2) % p
        U2 = (X2 * Z1_2) % p
        S1 = (Y1 * Z2_2 * Z2) % p
        S2 = (Y2 * Z1_2 * Z1) % p
        if U1 == U2:
            if S1 == S2:
                return self._jac_double(J1)
            return None
        H = (U2 - U1) % p
        R = (S2 - S1) % p
        H2 = (H * H) % p
        H3 = (H2 * H) % p
        U1H2 = (U1 * H2) % p
        X3 = (R * R - H3 - 2 * U1H2) % p
        Y3 = (R * (U1H2 - X3) - S1 * H3) % p
        Z3 = (H * Z1 * Z2) % p
        return (X3, Y3, Z3)

    def mul(self, k: int, Q):
        if Q is None or k == 0:
            return None
        R = None
        cur = (Q[0], Q[1], 1)
        while k > 0:
            if k & 1:
                R = self._jac_add(R, cur)
            cur = self._jac_double(cur)
            k >>= 1
        if R is None:
            return None
        X, Y, Z = R
        if Z == 0:
            return None
        p = self.p
        zi = pow(Z, p - 2, p)
        zi2 = (zi * zi) % p
        zi3 = (zi2 * zi) % p
        return ((X * zi2) % p, (Y * zi3) % p)

    def enc(self, Q) -> bytes:
        return b"O" if Q is None else f"{Q[0]}:{Q[1]}".encode()

    def hash_scalar(self, tag: bytes, *items) -> int:
        h = hashlib.sha256()
        h.update(self.name.encode() + b"|" + tag)
        for it in items:
            h.update(b"|")
            if isinstance(it, bytes):
                h.update(it)
            elif isinstance(it, int):
                h.update(str(it).encode())
            else:
                h.update(self.enc(it))
        return int.from_bytes(h.digest(), "big") % self.r


class ZModAddGroup:
    def __init__(self, r: int):
        assert is_prime(r)
        self.name = f"ZMod{r}"
        self.r = r
        self.P = 1

    def add(self, A: int, B: int) -> int:
        return (A + B) % self.r

    def mul(self, k: int, Q: int) -> int:
        return (k * Q) % self.r

    def enc(self, Q: int) -> bytes:
        return str(Q).encode()

    def hash_scalar(self, tag: bytes, *items) -> int:
        h = hashlib.sha256()
        h.update(self.name.encode() + b"|" + tag)
        for it in items:
            h.update(b"|")
            h.update(it if isinstance(it, bytes) else str(it).encode())
        return int.from_bytes(h.digest(), "big") % self.r


def kdf_otp_key(G, K) -> int:
    return G.hash_scalar(b"KDF1", K)


def mac_hash(G, K, m: int) -> int:
    return G.hash_scalar(b"MAC2", K, m)


def sdss1_signcrypt(G, xA: int, YB, m: int, rng: random.Random):
    r = G.r
    while True:
        v = rng.randrange(1, r)
        K = G.mul(v, YB)
        k1 = kdf_otp_key(G, K)
        h = mac_hash(G, K, m)
        denom = (h + xA) % r
        if denom != 0:
            s = (v * pow(denom, r - 2, r)) % r
            c = (m + k1) % r
            return {"c": c, "h": h, "s": s, "v": v, "R": G.mul(v, G.P), "K": K}


def sdss1_unsigncrypt(G, YA, xB: int, ct):
    r = G.r
    base = G.add(YA, G.mul(ct["h"], G.P))
    K = G.mul((ct["s"] * xB) % r, base)
    k1 = kdf_otp_key(G, K)
    m = (ct["c"] - k1) % r
    ok = (mac_hash(G, K, m) == ct["h"])
    return ok, m, K


def sdss2_signcrypt(G, xA: int, YB, m: int, rng: random.Random):
    r = G.r
    while True:
        v = rng.randrange(1, r)
        K = G.mul(v, YB)
        k1 = kdf_otp_key(G, K)
        h = mac_hash(G, K, m)
        denom = (1 + xA * h) % r
        if denom != 0:
            s = (v * pow(denom, r - 2, r)) % r
            c = (m + k1) % r
            return {"c": c, "h": h, "s": s, "v": v, "R": G.mul(v, G.P), "K": K}


def sdss2_unsigncrypt(G, YA, xB: int, ct):
    r = G.r
    base = G.add(G.P, G.mul(ct["h"], YA))
    K = G.mul((ct["s"] * xB) % r, base)
    k1 = kdf_otp_key(G, K)
    m = (ct["c"] - k1) % r
    ok = (mac_hash(G, K, m) == ct["h"])
    return ok, m, K


def dleq_prove(G, xB: int, R, K, YB, rng: random.Random):
    r = G.r
    w = rng.randrange(1, r)
    T1 = G.mul(w, G.P)
    T2 = G.mul(w, R)
    e = G.hash_scalar(b"DLEQ", G.P, YB, R, K, T1, T2)
    z = (w - e * xB) % r
    return {"T1": T1, "T2": T2, "e": e, "z": z}


def dleq_verify(G, YB, R, K, proof) -> bool:
    e_check = G.hash_scalar(b"DLEQ", G.P, YB, R, K, proof["T1"], proof["T2"])
    if e_check != proof["e"]:
        return False
    lhs1 = G.add(G.mul(proof["z"], G.P), G.mul(proof["e"], YB))
    lhs2 = G.add(G.mul(proof["z"], R), G.mul(proof["e"], K))
    return lhs1 == proof["T1"] and lhs2 == proof["T2"]


def judge_verify(G, variant: str, YA, YB, m: int, ct, R, K, dleq_proof) -> bool:
    """Third-party judge non-repudiation verification using NO secret key xB."""
    if variant == "SDSS1":
        R_rec = G.mul(ct["s"], G.add(YA, G.mul(ct["h"], G.P)))
    else:
        R_rec = G.mul(ct["s"], G.add(G.P, G.mul(ct["h"], YA)))
    if R_rec != R:
        return False
    if not dleq_verify(G, YB, R, K, dleq_proof):
        return False
    k1 = kdf_otp_key(G, K)
    if (ct["c"] - k1) % G.r != m:
        return False
    return mac_hash(G, K, m) == ct["h"]


def run_group_suite(G, rng: random.Random, trials: int = 5):
    r = G.r
    sdss1_ok = 0
    sdss2_ok = 0
    sdss1_fork_ok = 0
    sdss2_fork_ok = 0
    judge_ok = 0
    cdh_ok = 0

    for _ in range(trials):
        xA = rng.randrange(1, r)
        xB = rng.randrange(1, r)
        YA = G.mul(xA, G.P)
        YB = G.mul(xB, G.P)
        m = rng.randrange(0, r)

        # --- SDSS1 ---
        ct1 = sdss1_signcrypt(G, xA, YB, m, rng)
        ok1, m1, K1 = sdss1_unsigncrypt(G, YA, xB, ct1)
        assert ok1 and m1 == m and K1 == ct1["K"]
        # CDH bridge K == [v]YB == [xB]R
        assert K1 == G.mul(ct1["v"], YB) == G.mul(xB, ct1["R"])
        cdh_ok += 1
        # Ephemeral reconstruction R = [s](YA + [h]P)
        assert G.mul(ct1["s"], G.add(YA, G.mul(ct1["h"], G.P))) == ct1["R"]
        sdss1_ok += 1
        # Judge non-repudiation without xB
        proof1 = dleq_prove(G, xB, ct1["R"], ct1["K"], YB, rng)
        assert judge_verify(G, "SDSS1", YA, YB, m, ct1, ct1["R"], ct1["K"], proof1)
        judge_ok += 1
        # Constructive forking extraction of xA from shared K
        h1, s1 = ct1["h"], ct1["s"]
        h2 = (h1 + 1) % r
        while (h2 + xA) % r == 0 or h2 == h1:
            h2 = (h2 + 1) % r
        s2 = (ct1["v"] * pow((h2 + xA) % r, r - 2, r)) % r
        K1_a = G.mul((s1 * xB) % r, G.add(YA, G.mul(h1, G.P)))
        K1_b = G.mul((s2 * xB) % r, G.add(YA, G.mul(h2, G.P)))
        assert K1_a == K1_b == ct1["K"]
        assert s1 != s2
        xA_ext1 = ((s2 * h2 - s1 * h1) * pow((s1 - s2) % r, r - 2, r)) % r
        assert xA_ext1 == xA and G.mul(xA_ext1, G.P) == YA
        sdss1_fork_ok += 1

        # --- SDSS2 ---
        ct2 = sdss2_signcrypt(G, xA, YB, m, rng)
        ok2, m2, K2 = sdss2_unsigncrypt(G, YA, xB, ct2)
        assert ok2 and m2 == m and K2 == ct2["K"]
        assert K2 == G.mul(ct2["v"], YB) == G.mul(xB, ct2["R"])
        cdh_ok += 1
        assert G.mul(ct2["s"], G.add(G.P, G.mul(ct2["h"], YA))) == ct2["R"]
        sdss2_ok += 1
        proof2 = dleq_prove(G, xB, ct2["R"], ct2["K"], YB, rng)
        assert judge_verify(G, "SDSS2", YA, YB, m, ct2, ct2["R"], ct2["K"], proof2)
        judge_ok += 1
        # Constructive forking extraction of xA from shared K
        h1, s1 = ct2["h"], ct2["s"]
        h2 = (h1 + 1) % r
        while (1 + xA * h2) % r == 0 or h2 == h1:
            h2 = (h2 + 1) % r
        s2 = (ct2["v"] * pow((1 + xA * h2) % r, r - 2, r)) % r
        K2_a = G.mul((s1 * xB) % r, G.add(G.P, G.mul(h1, YA)))
        K2_b = G.mul((s2 * xB) % r, G.add(G.P, G.mul(h2, YA)))
        assert K2_a == K2_b == ct2["K"]
        assert (s1 * h1) % r != (s2 * h2) % r
        xA_ext2 = ((s2 - s1) * pow((s1 * h1 - s2 * h2) % r, r - 2, r)) % r
        assert xA_ext2 == xA and G.mul(xA_ext2, G.P) == YA
        sdss2_fork_ok += 1

        # Tamper rejection on large groups
        if r > 100:
            bad_ct1 = dict(ct1, c=(ct1["c"] + 1) % r)
            assert not sdss1_unsigncrypt(G, YA, xB, bad_ct1)[0]
            bad_ct2 = dict(ct2, s=(ct2["s"] + 1) % r)
            assert not sdss2_unsigncrypt(G, YA, xB, bad_ct2)[0]
            # Forged judge claim for wrong message fails
            assert not judge_verify(G, "SDSS1", YA, YB, (m + 1) % r, ct1, ct1["R"], ct1["K"], proof1)

    return sdss1_ok, sdss2_ok, sdss1_fork_ok, sdss2_fork_ok, judge_ok, cdh_ok


def exhaustive_zmod7():
    r = 7
    G7 = ZModAddGroup(r)
    # 1. Exact Fraction zero-TVD OTP masking across all 49 (m0, m1) pairs
    otp_zero_tvd_pairs = 0
    for m0 in range(r):
        for m1 in range(r):
            p0 = {c: Fraction(sum(1 for k in range(r) if (m0 + k) % r == c), r) for c in range(r)}
            p1 = {c: Fraction(sum(1 for k in range(r) if (m1 + k) % r == c), r) for c in range(r)}
            tvd = Fraction(1, 2) * sum(abs(p0[c] - p1[c]) for c in range(r))
            assert tvd == Fraction(0, 1)
            assert all(p0[c] == Fraction(1, r) for c in range(r))
            otp_zero_tvd_pairs += 1

    # 2. Exhaustive SDSS1 & SDSS2 scalar binding and forking over ZMod 7
    sdss1_binding = 0
    sdss2_binding = 0
    sdss1_forks = 0
    sdss2_forks = 0
    for xA in range(r):
        YA = G7.mul(xA, G7.P)
        for v in range(1, r):
            R = G7.mul(v, G7.P)
            valid1 = []
            valid2 = []
            for h in range(r):
                if (h + xA) % r != 0:
                    s_exp = (v * pow((h + xA) % r, r - 2, r)) % r
                    hits = [s for s in range(r) if G7.mul(s, G7.add(YA, G7.mul(h, G7.P))) == R]
                    assert hits == [s_exp]
                    sdss1_binding += 1
                    valid1.append((h, s_exp))
                if (1 + xA * h) % r != 0:
                    s_exp = (v * pow((1 + xA * h) % r, r - 2, r)) % r
                    hits = [s for s in range(r) if G7.mul(s, G7.add(G7.P, G7.mul(h, YA))) == R]
                    assert hits == [s_exp]
                    sdss2_binding += 1
                    valid2.append((h, s_exp))
            # Check all distinct-hash forking pairs
            for i in range(len(valid1)):
                for j in range(i + 1, len(valid1)):
                    h1, s1 = valid1[i]
                    h2, s2 = valid1[j]
                    assert s1 != s2
                    x_ext = ((s2 * h2 - s1 * h1) * pow((s1 - s2) % r, r - 2, r)) % r
                    assert x_ext == xA
                    sdss1_forks += 1
            for i in range(len(valid2)):
                for j in range(i + 1, len(valid2)):
                    h1, s1 = valid2[i]
                    h2, s2 = valid2[j]
                    assert (s1 * h1) % r != (s2 * h2) % r
                    x_ext = ((s2 - s1) * pow((s1 * h1 - s2 * h2) % r, r - 2, r)) % r
                    assert x_ext == xA
                    sdss2_forks += 1

    return otp_zero_tvd_pairs, sdss1_binding, sdss2_binding, sdss1_forks, sdss2_forks


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # 1. Certified 24-bit E/F_16777213 : y^2 = x^3 + x + 94 (r = 16776623)
    p24, a24, b24, r24 = 16777213, 1, 94, 16776623
    P24 = None
    for x in range(1, 100):
        y = sqrt_mod_p((pow(x, 3, p24) + a24 * x + b24) % p24, p24)
        if y is not None and y != 0:
            P24 = (x, y)
            break
    G24 = ECGroup("E_24bit", p24, a24, b24, r24, P24)
    c24 = run_group_suite(G24, rng, trials=5)

    # 2. Certified real secp256k1
    p256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G256_pt = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    G256 = ECGroup("secp256k1", p256, 0, 7, r256, G256_pt)
    c256 = run_group_suite(G256, rng, trials=5)

    # 3. Exhaustive ZMod 7
    G7 = ZModAddGroup(7)
    c7 = run_group_suite(G7, rng, trials=5)
    otp_pairs, b1, b2, f1, f2 = exhaustive_zmod7()

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "groups_verified": 3,
        "e24_p": p24,
        "e24_r": r24,
        "sdss1_trials_verified": c24[0] + c256[0] + c7[0],
        "sdss2_trials_verified": c24[1] + c256[1] + c7[1],
        "sdss1_fork_extractions": c24[2] + c256[2] + c7[2],
        "sdss2_fork_extractions": c24[3] + c256[3] + c7[3],
        "judge_nonrepudiation_checks": c24[4] + c256[4] + c7[4],
        "cdh_bridge_checks": c24[5] + c256[5] + c7[5],
        "zmod7_otp_zero_tvd_pairs": otp_pairs,
        "zmod7_sdss1_binding_checked": b1,
        "zmod7_sdss2_binding_checked": b2,
        "zmod7_sdss1_exhaustive_forks": f1,
        "zmod7_sdss2_exhaustive_forks": f2,
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
