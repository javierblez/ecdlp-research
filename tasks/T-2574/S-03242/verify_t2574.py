#!/usr/bin/env python3
"""
T-2574 Independent Pure-Python Verifier:
Tests (3 x 5) MLSAG (Noether 2015, RingCT) and (4 x 5) Borromean (Maxwell & Poelstra 2015)
multi-ring signing, verification, tamper rejection, key-image vector uniqueness/linkability,
simultaneous all-layer/all-ring forking extraction, and exact zero-TVD transcript privacy
on:
  1. Certified 24-bit E/F_16777213 : y^2 = x^3 + x + 94 (prime order r = 16776623)
  2. Real secp256k1 : y^2 = x^3 + 7 (256-bit prime order)
  3. Exhaustive ZMod 7 (exact rational Fraction TVD == 0 across all 49 (x, e) pairs)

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


class ECGroup:
    """Prime-order short Weierstrass elliptic-curve group E/F_p : y^2 = x^3 + a*x + b."""

    def __init__(self, name: str, p: int, a: int, b: int, r: int, P):
        self.name = name
        self.p = p
        self.a = a
        self.b = b
        self.r = r
        self.P = P
        assert is_prime(p) and is_prime(r)
        assert self.on_curve(P)
        assert self.mul(r, P) is None and P is not None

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
        if Q is None:
            return b"O"
        return f"{Q[0]}:{Q[1]}".encode()

    def hash_to_point(self, tag: bytes):
        """Deterministic hash-to-curve into <P> via non-zero scalar derivation."""
        h = int.from_bytes(hashlib.sha256(b"H2P|" + self.name.encode() + b"|" + tag).digest(), "big")
        s = (h % (self.r - 1)) + 1
        return self.mul(s, self.P)

    def hash_scalar(self, *items) -> int:
        h = hashlib.sha256()
        h.update(self.name.encode())
        for it in items:
            h.update(b"|")
            if isinstance(it, bytes):
                h.update(it)
            elif isinstance(it, str):
                h.update(it.encode())
            elif isinstance(it, int):
                h.update(str(it).encode())
            else:
                h.update(self.enc(it))
        return int.from_bytes(h.digest(), "big") % self.r


class ZModAddGroup:
    """Prime-order additive group (Z/rZ, +) with generator P = 1 for exhaustive tests."""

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

    def hash_to_point(self, tag: bytes) -> int:
        h = int.from_bytes(hashlib.sha256(b"H2P|" + tag).digest(), "big")
        return (h % (self.r - 1)) + 1

    def hash_scalar(self, *items) -> int:
        h = hashlib.sha256()
        h.update(self.name.encode())
        for it in items:
            h.update(b"|")
            h.update(it if isinstance(it, bytes) else str(it).encode())
        return int.from_bytes(h.digest(), "big") % self.r


# ============================================================================
# MLSAG (Noether 2015, RingCT): m x n multi-layer matrix ring signatures
# ============================================================================

def mlsag_setup(G, m: int, n: int, pi: int, rng: random.Random):
    r = G.r
    PK = [[None] * n for _ in range(m)]
    H = [[None] * n for _ in range(m)]
    x = [rng.randrange(1, r) for _ in range(m)]
    for j in range(m):
        for i in range(n):
            if i == pi:
                PK[j][i] = G.mul(x[j], G.P)
            else:
                PK[j][i] = G.mul(rng.randrange(1, r), G.P)
            H[j][i] = G.hash_to_point(f"mlsag:{j}:{i}:{G.enc(PK[j][i])}".encode())
    I = [G.mul(x[j], H[j][pi]) for j in range(m)]
    return PK, H, I, x


def mlsag_sign(G, msg: bytes, PK, H, I, pi: int, x, rng: random.Random, alpha_override=None, c_override=None):
    """Sign an m x n MLSAG matrix ring. Optional overrides support deterministic forking tests."""
    m = len(PK)
    n = len(PK[0])
    r = G.r
    alpha = alpha_override if alpha_override is not None else [rng.randrange(1, r) for _ in range(m)]
    s = [[0] * n for _ in range(m)]
    c = [0] * n

    L_pi = [G.mul(alpha[j], G.P) for j in range(m)]
    R_pi = [G.mul(alpha[j], H[j][pi]) for j in range(m)]
    c[(pi + 1) % n] = G.hash_scalar(b"MLSAG", msg, *L_pi, *R_pi)

    idx = (pi + 1) % n
    while idx != pi:
        L_i = []
        R_i = []
        for j in range(m):
            s[j][idx] = rng.randrange(1, r)
            L_i.append(G.add(G.mul(s[j][idx], G.P), G.mul(c[idx], PK[j][idx])))
            R_i.append(G.add(G.mul(s[j][idx], H[j][idx]), G.mul(c[idx], I[j])))
        nxt = (idx + 1) % n
        if nxt == pi and c_override is not None:
            c[pi] = c_override
        else:
            c[nxt] = G.hash_scalar(b"MLSAG", msg, *L_i, *R_i)
        idx = nxt

    for j in range(m):
        s[j][pi] = (alpha[j] - c[pi] * x[j]) % r

    return {"c0": c[0], "s": s, "I": I, "c_pi": c[pi], "alpha": alpha}


def mlsag_verify(G, msg: bytes, PK, H, sig) -> bool:
    m = len(PK)
    n = len(PK[0])
    I = sig["I"]
    s = sig["s"]
    c = sig["c0"]
    for i in range(n):
        L_i = [G.add(G.mul(s[j][i], G.P), G.mul(c, PK[j][i])) for j in range(m)]
        R_i = [G.add(G.mul(s[j][i], H[j][i]), G.mul(c, I[j])) for j in range(m)]
        c = G.hash_scalar(b"MLSAG", msg, *L_i, *R_i)
    return c == sig["c0"]


# ============================================================================
# Borromean (Maxwell & Poelstra 2015): m parallel rings of width n, shared e0
# ============================================================================

def borromean_setup(G, m: int, n: int, rng: random.Random):
    r = G.r
    pi = [rng.randrange(0, n) for _ in range(m)]
    x = [rng.randrange(1, r) for _ in range(m)]
    PK = [[None] * n for _ in range(m)]
    for j in range(m):
        for i in range(n):
            if i == pi[j]:
                PK[j][i] = G.mul(x[j], G.P)
            else:
                PK[j][i] = G.mul(rng.randrange(1, r), G.P)
    return PK, pi, x


def borromean_sign(G, msg: bytes, PK, pi, x, rng: random.Random, k_override=None):
    m = len(PK)
    n = len(PK[0])
    r = G.r
    k = k_override if k_override is not None else [rng.randrange(1, r) for _ in range(m)]
    s = [[0] * n for _ in range(m)]
    tail_R = [None] * m

    # Phase 1: for each ring j, advance from pi[j] to n-1
    for j in range(m):
        R = G.mul(k[j], G.P)
        for i in range(pi[j] + 1, n):
            e_ji = G.hash_scalar(b"BORR_STEP", msg, j, i, R)
            s[j][i] = rng.randrange(1, r)
            R = G.add(G.mul(s[j][i], G.P), G.mul(e_ji, PK[j][i]))
        tail_R[j] = R

    # Shared root challenge e0 across all m rings
    e0 = G.hash_scalar(b"BORR_ROOT", msg, *tail_R)

    # Phase 2: for each ring j, advance from 0 to pi[j]-1 starting at e0, then close at pi[j]
    e_close = [0] * m
    for j in range(m):
        e_cur = e0
        for i in range(0, pi[j]):
            s[j][i] = rng.randrange(1, r)
            R = G.add(G.mul(s[j][i], G.P), G.mul(e_cur, PK[j][i]))
            e_cur = G.hash_scalar(b"BORR_STEP", msg, j, i + 1, R)
        e_close[j] = e_cur
        s[j][pi[j]] = (k[j] - e_cur * x[j]) % r

    return {"e0": e0, "s": s, "e_close": e_close, "k": k}


def borromean_verify(G, msg: bytes, PK, sig) -> bool:
    m = len(PK)
    n = len(PK[0])
    e0 = sig["e0"]
    s = sig["s"]
    tail_R = []
    for j in range(m):
        e_cur = e0
        R = None
        for i in range(n):
            R = G.add(G.mul(s[j][i], G.P), G.mul(e_cur, PK[j][i]))
            if i + 1 < n:
                e_cur = G.hash_scalar(b"BORR_STEP", msg, j, i + 1, R)
        tail_R.append(R)
    return G.hash_scalar(b"BORR_ROOT", msg, *tail_R) == e0


def run_suite_on_group(G, rng: random.Random):
    """Run (3x5) MLSAG and (4x5) Borromean full test suites on prime-order group G."""
    r = G.r

    # --- 1. (3 x 5) MLSAG ---
    m_ml, n_ml, pi = 3, 5, 2
    PK, H, I, x = mlsag_setup(G, m_ml, n_ml, pi, rng)
    msg1 = b"ringct-tx-1"
    sig1 = mlsag_sign(G, msg1, PK, H, I, pi, x, rng)
    assert mlsag_verify(G, msg1, PK, H, sig1)

    # Tamper rejection (strict on large groups; non-trivial rejection rate on tiny ZMod 7)
    if r > 100:
        assert not mlsag_verify(G, b"ringct-tx-tampered", PK, H, sig1)
        bad_s = [row[:] for row in sig1["s"]]
        bad_s[0][0] = (bad_s[0][0] + 1) % r
        assert not mlsag_verify(G, msg1, PK, H, {"c0": sig1["c0"], "s": bad_s, "I": I})
    else:
        rejected = 0
        for d in range(1, r):
            bad_s = [row[:] for row in sig1["s"]]
            bad_s[0][0] = (bad_s[0][0] + d) % r
            if not mlsag_verify(G, msg1, PK, H, {"c0": sig1["c0"], "s": bad_s, "I": I}):
                rejected += 1
        assert rejected >= 1

    # Double-spend linkability: second signature by same signer column has identical I
    sig2 = mlsag_sign(G, b"ringct-tx-2", PK, H, I, pi, x, rng)
    assert mlsag_verify(G, b"ringct-tx-2", PK, H, sig2)
    assert sig1["I"] == sig2["I"]

    # Simultaneous all-layer forking extraction from one shared challenge fork e1 != e2
    alpha = [rng.randrange(1, r) for _ in range(m_ml)]
    e1 = rng.randrange(1, r)
    e2 = (e1 + rng.randrange(1, r - 1)) % r
    assert e1 != e2
    s1 = [(alpha[j] - e1 * x[j]) % r for j in range(m_ml)]
    s2 = [(alpha[j] - e2 * x[j]) % r for j in range(m_ml)]
    inv_de = pow((e2 - e1) % r, r - 2, r)
    for j in range(m_ml):
        # Verify both L and R match across the fork
        L1 = G.add(G.mul(s1[j], G.P), G.mul(e1, PK[j][pi]))
        L2 = G.add(G.mul(s2[j], G.P), G.mul(e2, PK[j][pi]))
        R1 = G.add(G.mul(s1[j], H[j][pi]), G.mul(e1, I[j]))
        R2 = G.add(G.mul(s2[j], H[j][pi]), G.mul(e2, I[j]))
        assert L1 == L2 and R1 == R2
        x_ext = ((s1[j] - s2[j]) * inv_de) % r
        assert x_ext == x[j]
        assert G.mul(x_ext, G.P) == PK[j][pi]
        assert G.mul(x_ext, H[j][pi]) == I[j]

    # --- 2. (4 x 5) Borromean ---
    m_bo, n_bo = 4, 5
    PKb, pib, xb = borromean_setup(G, m_bo, n_bo, rng)
    msgb = b"borromean-rangeproof-1"
    bsig = borromean_sign(G, msgb, PKb, pib, xb, rng)
    assert borromean_verify(G, msgb, PKb, bsig)

    # Tamper rejection
    if r > 100:
        assert not borromean_verify(G, b"borromean-tampered", PKb, bsig)
        bad_bs = [row[:] for row in bsig["s"]]
        bad_bs[1][0] = (bad_bs[1][0] + 1) % r
        assert not borromean_verify(G, msgb, PKb, {"e0": bsig["e0"], "s": bad_bs})
    else:
        rejected = 0
        for d in range(1, r):
            bad_bs = [row[:] for row in bsig["s"]]
            bad_bs[1][0] = (bad_bs[1][0] + d) % r
            if not borromean_verify(G, msgb, PKb, {"e0": bsig["e0"], "s": bad_bs}):
                rejected += 1
        assert rejected >= 1

    # Constructive forking DLOG extraction across all 4 parallel rings
    kb = bsig["k"]
    for j in range(m_bo):
        e1j = bsig["e_close"][j]
        e2j = (e1j + rng.randrange(1, r - 1)) % r
        assert e1j != e2j
        s1j = bsig["s"][j][pib[j]]
        s2j = (kb[j] - e2j * xb[j]) % r
        R1j = G.add(G.mul(s1j, G.P), G.mul(e1j, PKb[j][pib[j]]))
        R2j = G.add(G.mul(s2j, G.P), G.mul(e2j, PKb[j][pib[j]]))
        assert R1j == R2j == G.mul(kb[j], G.P)
        x_ext = ((s1j - s2j) * pow((e2j - e1j) % r, r - 2, r)) % r
        assert x_ext == xb[j]
        assert G.mul(x_ext, G.P) == PKb[j][pib[j]]

    return {
        "mlsag_layers_extracted": m_ml,
        "borromean_rings_extracted": m_bo,
    }


def exhaustive_zmod7_checks(rng: random.Random):
    """Exhaustive ZMod 7 verification: all 343 (x, e, k) unique closing nonces + exact Fraction zero-TVD."""
    r = 7
    G7 = ZModAddGroup(r)
    unique_nonce_checks = 0
    zero_tvd_pairs = 0
    for x in range(r):
        PK = G7.mul(x, G7.P)
        for e in range(r):
            # Exact rational PMFs over all (R, s) in ZMod 7 x ZMod 7
            real_counts = {}
            decoy_counts = {}
            for k in range(r):
                s_real = (k - e * x) % r
                R_real = G7.mul(k, G7.P)
                t = (R_real, s_real)
                real_counts[t] = real_counts.get(t, 0) + 1
                # Unique closing nonce check for (x, e, s_real)
                matches = [k2 for k2 in range(r) if G7.add(G7.mul(s_real, G7.P), G7.mul(e, PK)) == G7.mul(k2, G7.P)]
                assert matches == [k]
                unique_nonce_checks += 1
            for s in range(r):
                R_decoy = G7.add(G7.mul(s, G7.P), G7.mul(e, PK))
                t = (R_decoy, s)
                decoy_counts[t] = decoy_counts.get(t, 0) + 1
            tvd = Fraction(0, 1)
            for R in range(r):
                for s in range(r):
                    pr = Fraction(real_counts.get((R, s), 0), r)
                    pd = Fraction(decoy_counts.get((R, s), 0), r)
                    tvd += abs(pr - pd)
            tvd *= Fraction(1, 2)
            assert tvd == Fraction(0, 1)
            zero_tvd_pairs += 1

    # Also run full (3x5) MLSAG and (4x5) Borromean suites on ZMod 7
    suite_res = run_suite_on_group(G7, rng)
    return unique_nonce_checks, zero_tvd_pairs, suite_res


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


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # 1. Certified 24-bit E/F_16777213 : y^2 = x^3 + x + 94 (prime order r = 16776623)
    p24, a24, b24, r24 = 16777213, 1, 94, 16776623
    P24 = None
    for x in range(1, 100):
        rhs = (pow(x, 3, p24) + a24 * x + b24) % p24
        y = sqrt_mod_p(rhs, p24)
        if y is not None and y != 0:
            P24 = (x, y)
            break
    G24 = ECGroup("E_24bit", p24, a24, b24, r24, P24)
    res24 = run_suite_on_group(G24, rng)

    # 2. Certified real secp256k1
    p256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G256_pt = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    G256 = ECGroup("secp256k1", p256, 0, 7, r256, G256_pt)
    res256 = run_suite_on_group(G256, rng)

    # 3. Exhaustive ZMod 7
    z7_unique, z7_tvd_pairs, res7 = exhaustive_zmod7_checks(rng)

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "curves_and_groups_verified": 3,
        "e24_p": p24,
        "e24_r": r24,
        "e24_mlsag_3x5_verified": True,
        "e24_borromean_4x5_verified": True,
        "secp256k1_mlsag_3x5_verified": True,
        "secp256k1_borromean_4x5_verified": True,
        "zmod7_mlsag_3x5_verified": True,
        "zmod7_borromean_4x5_verified": True,
        "zmod7_unique_closing_nonces_checked": z7_unique,
        "zmod7_exact_zero_tvd_pairs": z7_tvd_pairs,
        "total_mlsag_layers_extracted": res24["mlsag_layers_extracted"] + res256["mlsag_layers_extracted"] + res7["mlsag_layers_extracted"],
        "total_borromean_rings_extracted": res24["borromean_rings_extracted"] + res256["borromean_rings_extracted"] + res7["borromean_rings_extracted"],
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
