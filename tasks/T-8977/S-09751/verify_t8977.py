#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8977 (ECDLP.R385.H3):
Ed25519 a = -1 fast 8M addition add-2008-hwcd-3 and exact negation.

Verifies:
  - add-2008-hwcd-3 equals 4 * add-2008-hwcd at a = -1 coordinatewise on
    Ed25519 and five small prime twisted Edwards curves;
  - adding P and -P = (-X, Y, Z, -T) via add-2008-hwcd-3 gives X3 = T3 = 0,
    Y3 = Z3, representing the neutral point (0 : 1 : 1 : 0);
  - three official RFC 8032 Ed25519 test vectors (public key derivation,
    signing, and verification) using add-2008-hwcd-3 for scalar
    multiplication, plus tampered-signature rejection;
  - a pure-Python Ed25519 benchmark of add-2008-hwcd-3 vs generic
    add-2008-hwcd (timing on stderr only; timing-free result JSON).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import hashlib
import json
import random
import sys
import time

SEED = 8977
P = (1 << 255) - 19
A_ED = P - 1  # a = -1 mod p
D_ED = (-121665 * pow(121666, -1, P)) % P
L = (1 << 252) + 27742317777372353535851937790883648493
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960

SMALL_CURVES = (
    ("p17_am1_d3", 17, 16, 3),
    ("p29_am1_d2", 29, 28, 2),
    ("p37_am1_d2", 37, 36, 2),
    ("p41_am1_d3", 41, 40, 3),
    ("p53_am1_d2", 53, 52, 2),
)

RFC8032_VECTORS = (
    (
        "test1",
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        "",
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
    ),
    (
        "test2",
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        "72",
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
    ),
    (
        "test3",
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        "af82",
        "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
        "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
    ),
)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p == P:
        if legendre(n, p) != 1:
            return None
        x = pow(n, (p + 3) // 8, p)
        if x * x % p != n:
            x = x * pow(2, (p - 1) // 4, p) % p
        if x * x % p != n:
            return None
        return min(x, p - x)
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        x = pow(n, (p + 1) // 4, p)
        return min(x, p - x)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def hwcd_add(a, d, P1, P2, p):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A0 = X1 * X2 % p
    B0 = Y1 * Y2 % p
    C0 = d * T1 % p * T2 % p
    D0 = Z1 * Z2 % p
    E = ((X1 + Y1) * (X2 + Y2) - A0 - B0) % p
    F = (D0 - C0) % p
    G = (D0 + C0) % p
    H = (B0 - a * A0) % p
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def hwcd_add3(d, P1, P2, p):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A0 = (Y1 - X1) * (Y2 - X2) % p
    B0 = (Y1 + X1) * (Y2 + X2) % p
    C0 = 2 * d * T1 % p * T2 % p
    D0 = 2 * Z1 * Z2 % p
    E = (B0 - A0) % p
    F = (D0 - C0) % p
    G = (D0 + C0) % p
    H = (B0 + A0) % p
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def on_ext(Pt, a, d, p):
    X, Y, Z, T = Pt
    return ((X * Y - Z * T) % p == 0 and
            (a * X * X + Y * Y - Z * Z - d * T * T) % p == 0)


def proj_eq(P1, P2, p):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    return ((X1 * Z2 - X2 * Z1) % p == 0 and
            (Y1 * Z2 - Y2 * Z1) % p == 0 and
            (T1 * Z2 - T2 * Z1) % p == 0 and
            (Z1 * Z2) % p != 0)


def neg_ext(Pt, p):
    X, Y, Z, T = Pt
    return ((-X) % p, Y, Z, (-T) % p)


def affine_lift(x, y, p):
    x %= p
    y %= p
    return (x, y, 1, x * y % p)


def enumerate_points(p, a, d):
    pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        y2 = (1 - a * x * x) % p * pow(den, -1, p) % p
        y = sqrt_mod(y2, p)
        if y is None:
            continue
        ylo = min(y, p - y)
        pts.append(affine_lift(x, ylo, p))
        if ylo != 0:
            pts.append(affine_lift(x, p - ylo, p))
    return pts


def sample_ed25519_points(count):
    rng = random.Random(SEED)
    pts = []
    seen = set()
    # First include deterministic small scalar multiples of base point using
    # the fast addition itself (later also checked on lifted points).
    base = affine_lift(BX, BY, P)
    cur = (0, 1, 1, 0)
    for _ in range(min(16, count)):
        cur = hwcd_add3(D_ED, cur, base, P)
        aff = to_affine(cur, P)
        if aff not in seen:
            seen.add(aff)
            pts.append(cur)
    while len(pts) < count:
        x = rng.randrange(P)
        den = (1 - D_ED * x * x) % P
        if den == 0:
            continue
        rhs = (1 - A_ED * x * x) % P * pow(den, -1, P) % P
        y = sqrt_mod(rhs, P)
        if y is None:
            continue
        aff = (x, y)
        if aff in seen:
            continue
        seen.add(aff)
        pts.append(affine_lift(x, y, P))
    return pts


def to_affine(Pt, p):
    X, Y, Z, T = Pt
    if Z % p == 0:
        return None
    zi = pow(Z, -1, p)
    return (X * zi % p, Y * zi % p)


def scalar_mul_add3(k, Pt, p, d):
    res = (0, 1, 1, 0)
    cur = Pt
    m = k
    while m > 0:
        if m & 1:
            res = hwcd_add3(d, res, cur, p)
        cur = hwcd_add3(d, cur, cur, p)
        m >>= 1
    return res


def scalar_mul_general(k, Pt, p, d):
    res = (0, 1, 1, 0)
    cur = Pt
    m = k
    while m > 0:
        if m & 1:
            res = hwcd_add(A_ED, d, res, cur, p)
        cur = hwcd_add(A_ED, d, cur, cur, p)
        m >>= 1
    return res


def encode_point(Pt, p):
    aff = to_affine(Pt, p)
    x, y = aff
    enc = bytearray(y.to_bytes(32, "little"))
    if x & 1:
        enc[31] |= 0x80
    return bytes(enc)


def decode_point(enc, p, d):
    if len(enc) != 32:
        return None
    sign = enc[31] >> 7
    yb = bytearray(enc)
    yb[31] &= 0x7F
    y = int.from_bytes(yb, "little")
    if y >= p:
        return None
    y2 = y * y % p
    den = (1 + d * y2) % p
    if den == 0:
        return None
    x2 = (y2 - 1) * pow(den, -1, p) % p
    x = sqrt_mod(x2, p)
    if x is None:
        return None
    if x == 0 and sign == 1:
        return None
    if (x & 1) != sign:
        x = p - x
    return affine_lift(x, y, p)


def sha512(data):
    return hashlib.sha512(data).digest()


def clamp_scalar(seed):
    h = sha512(seed)
    ab = bytearray(h[:32])
    ab[0] &= 248
    ab[31] &= 127
    ab[31] |= 64
    a = int.from_bytes(ab, "little")
    return a, h[32:]


def ed_public_key(seed):
    a, _ = clamp_scalar(seed)
    return encode_point(scalar_mul_add3(a, affine_lift(BX, BY, P), P, D_ED), P)


def ed_sign(seed, msg):
    a, prefix = clamp_scalar(seed)
    A_enc = encode_point(scalar_mul_add3(a, affine_lift(BX, BY, P), P, D_ED), P)
    r = int.from_bytes(sha512(prefix + msg), "little") % L
    R_pt = scalar_mul_add3(r, affine_lift(BX, BY, P), P, D_ED)
    R_enc = encode_point(R_pt, P)
    k = int.from_bytes(sha512(R_enc + A_enc + msg), "little") % L
    S = (r + k * a) % L
    return R_enc + S.to_bytes(32, "little")


def ed_verify(pub, msg, sig):
    if len(pub) != 32 or len(sig) != 64:
        return False
    R_enc = sig[:32]
    S = int.from_bytes(sig[32:], "little")
    if S >= L:
        return False
    A_pt = decode_point(pub, P, D_ED)
    R_pt = decode_point(R_enc, P, D_ED)
    if A_pt is None or R_pt is None:
        return False
    k = int.from_bytes(sha512(R_enc + pub + msg), "little") % L
    SB = scalar_mul_add3(S, affine_lift(BX, BY, P), P, D_ED)
    RkA = hwcd_add3(D_ED, R_pt, scalar_mul_add3(k, A_pt, P, D_ED), P)
    return proj_eq(SB, RkA, P)


def main():
    t0 = time.perf_counter()
    violations = 0

    # RFC 8032 vectors.
    vector_results = []
    all_pub_ok = True
    all_sign_ok = True
    all_verify_ok = True
    all_tamper_reject_ok = True
    for label, sk_hex, pk_hex, msg_hex, sig_hex in RFC8032_VECTORS:
        seed = bytes.fromhex(sk_hex)
        msg = bytes.fromhex(msg_hex)
        expected_pub = bytes.fromhex(pk_hex)
        expected_sig = bytes.fromhex(sig_hex)
        pub = ed_public_key(seed)
        sig = ed_sign(seed, msg)
        pub_ok = (pub == expected_pub)
        sign_ok = (sig == expected_sig)
        verify_ok = ed_verify(expected_pub, msg, expected_sig)
        tampered = bytearray(expected_sig)
        tampered[0] ^= 1
        tamper_reject_ok = not ed_verify(expected_pub, msg, bytes(tampered))
        if not pub_ok:
            all_pub_ok = False
            violations += 1
        if not sign_ok:
            all_sign_ok = False
            violations += 1
        if not verify_ok:
            all_verify_ok = False
            violations += 1
        if not tamper_reject_ok:
            all_tamper_reject_ok = False
            violations += 1
        vector_results.append({
            "label": label,
            "pub_ok": pub_ok,
            "sign_ok": sign_ok,
            "verify_ok": verify_ok,
            "tamper_reject_ok": tamper_reject_ok,
            "pub_hex": pub.hex(),
            "sig_hex": sig.hex(),
        })

    # Exact 4x scaling and P + (-P) on Ed25519.
    ed_points = sample_ed25519_points(32)
    ed_pairs = 0
    ed_scale_ok = 0
    ed_neg_ok = 0
    ed_on_curve = 0
    for P1 in ed_points:
        if on_ext(P1, A_ED, D_ED, P):
            ed_on_curve += 1
        else:
            violations += 1
        outn = hwcd_add3(D_ED, P1, neg_ext(P1, P), P)
        if (outn[0] == 0 and outn[3] == 0 and outn[1] == outn[2]
                and outn[1] % P != 0):
            ed_neg_ok += 1
        else:
            violations += 1
        for P2 in ed_points:
            ed_pairs += 1
            R3 = hwcd_add3(D_ED, P1, P2, P)
            Rg = hwcd_add(A_ED, D_ED, P1, P2, P)
            exp = (4 * Rg[0] % P, 4 * Rg[1] % P,
                   4 * Rg[2] % P, 4 * Rg[3] % P)
            if R3 == exp:
                ed_scale_ok += 1
            else:
                violations += 1

    # Exact 4x scaling and P + (-P) exhaustively on 5 small curves.
    small_results = []
    for name, p, a, d in SMALL_CURVES:
        pts = enumerate_points(p, a, d)
        pairs = 0
        scale_ok = 0
        neg_ok = 0
        curve_ok = 0
        for P1 in pts:
            if on_ext(P1, a, d, p):
                curve_ok += 1
            else:
                violations += 1
            outn = hwcd_add3(d, P1, neg_ext(P1, p), p)
            if (outn[0] == 0 and outn[3] == 0 and outn[1] == outn[2]
                    and outn[1] % p != 0):
                neg_ok += 1
            else:
                violations += 1
            for P2 in pts:
                pairs += 1
                R3 = hwcd_add3(d, P1, P2, p)
                Rg = hwcd_add(a, d, P1, P2, p)
                exp = (4 * Rg[0] % p, 4 * Rg[1] % p,
                       4 * Rg[2] % p, 4 * Rg[3] % p)
                if R3 == exp:
                    scale_ok += 1
                else:
                    violations += 1
        small_results.append({
            "name": name, "p": p, "a": a, "d": d, "points": len(pts),
            "pairs": pairs, "scale_ok": scale_ok, "neg_ok": neg_ok,
            "curve_ok": curve_ok, "ok": (scale_ok == pairs and
                                         neg_ok == len(pts) and
                                         curve_ok == len(pts)),
        })
        if not small_results[-1]["ok"]:
            violations += 1

    # Benchmark add-2008-hwcd-3 vs generic add-2008-hwcd on Ed25519.
    bench_scalar = (1 << 252) + 12345678901234567890
    bench_pt = affine_lift(BX, BY, P)
    tb0 = time.perf_counter()
    bench_r3 = scalar_mul_add3(bench_scalar, bench_pt, P, D_ED)
    tb1 = time.perf_counter()
    tg0 = time.perf_counter()
    bench_rg = scalar_mul_general(bench_scalar, bench_pt, P, D_ED)
    tg1 = time.perf_counter()
    bench_equal = proj_eq(bench_r3, bench_rg, P)
    if not bench_equal:
        violations += 1
    add3_time = tb1 - tb0
    general_time = tg1 - tg0
    wall_speedup = general_time / add3_time if add3_time > 0 else 0.0

    all_ok = (
        violations == 0
        and all_pub_ok and all_sign_ok and all_verify_ok
        and all_tamper_reject_ok
        and ed_on_curve == len(ed_points)
        and ed_neg_ok == len(ed_points)
        and ed_scale_ok == ed_pairs
        and all(r["ok"] for r in small_results)
        and bench_equal
    )

    out = {
        "task": "T-8977",
        "theorem": "ECDLP.R385.H3",
        "seed": SEED,
        "rfc_vectors_total": len(RFC8032_VECTORS),
        "rfc_all_pub_ok": all_pub_ok,
        "rfc_all_sign_ok": all_sign_ok,
        "rfc_all_verify_ok": all_verify_ok,
        "rfc_all_tamper_reject_ok": all_tamper_reject_ok,
        "ed25519_points_tested": len(ed_points),
        "ed25519_points_on_curve_ok": ed_on_curve,
        "ed25519_pairs_tested": ed_pairs,
        "ed25519_4x_scaling_ok": ed_scale_ok,
        "ed25519_negation_neutral_ok": ed_neg_ok,
        "small_curves_total": len(small_results),
        "small_curves_all_ok": all(r["ok"] for r in small_results),
        "benchmark_scalar_bits": (1 << 252).bit_length() + 0,
        "benchmark_add3_equals_general_ok": bench_equal,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    # Replace scalar bit estimate with actual bench scalar bit length.
    out["benchmark_scalar_bits"] = bench_scalar.bit_length()
    for idx, vr in enumerate(vector_results):
        out.update({
            f"v{idx}_label": vr["label"],
            f"v{idx}_pub_ok": vr["pub_ok"],
            f"v{idx}_sign_ok": vr["sign_ok"],
            f"v{idx}_verify_ok": vr["verify_ok"],
            f"v{idx}_tamper_reject_ok": vr["tamper_reject_ok"],
            f"v{idx}_pub_hex": vr["pub_hex"],
            f"v{idx}_sig_hex": vr["sig_hex"],
        })
    for idx, r in enumerate(small_results):
        out.update({
            f"c{idx}_name": r["name"],
            f"c{idx}_p": r["p"],
            f"c{idx}_a": r["a"],
            f"c{idx}_d": r["d"],
            f"c{idx}_points": r["points"],
            f"c{idx}_pairs": r["pairs"],
            f"c{idx}_scale_ok": r["scale_ok"],
            f"c{idx}_neg_ok": r["neg_ok"],
            f"c{idx}_curve_ok": r["curve_ok"],
            f"c{idx}_ok": r["ok"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| RFC 8032 vector | pub | sign | verify | tamper reject |",
          file=sys.stderr)
    print("|---|---|---|---|---|", file=sys.stderr)
    for vr in vector_results:
        print(
            f"| {vr['label']} | {vr['pub_ok']} | {vr['sign_ok']} | "
            f"{vr['verify_ok']} | {vr['tamper_reject_ok']} |",
            file=sys.stderr,
        )
    print(
        f"| Ed25519 scaling | pairs={ed_pairs} | 4x_ok={ed_scale_ok} | "
        f"neg_neutral={ed_neg_ok}/{len(ed_points)} | "
        f"on_curve={ed_on_curve}/{len(ed_points)} |", file=sys.stderr)
    for r in small_results:
        print(
            f"| {r['name']} | points={r['points']} | pairs={r['pairs']} | "
            f"4x_ok={r['scale_ok']} | neg_ok={r['neg_ok']} | "
            f"curve_ok={r['curve_ok']} | ok={r['ok']} |", file=sys.stderr)
    print(
        f"Benchmark Ed25519 scalar ({bench_scalar.bit_length()} bits): "
        f"add3={add3_time:.6f}s, general={general_time:.6f}s, "
        f"speedup={wall_speedup:.4f}x, equal={bench_equal}",
        file=sys.stderr)
    print(
        f"Completed T-8977 verification in {elapsed:.3f}s; "
        f"rfc={all_pub_ok and all_sign_ok and all_verify_ok and all_tamper_reject_ok}, "
        f"ed_scale={ed_scale_ok}/{ed_pairs}, ed_neg={ed_neg_ok}/{len(ed_points)}, "
        f"small_ok={all(r['ok'] for r in small_results)}, "
        f"verdict={'verified' if all_ok else 'failed'}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
