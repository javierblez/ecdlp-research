#!/usr/bin/env python3
"""Fresh T-8572 verifier: Pedersen homomorphism, trapdoor ECDLP extraction, DLEQ."""

from __future__ import annotations

import hashlib
import json
import time
from typing import Optional, Tuple

# Exact secp256k1 domain parameters.
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

Point = Optional[Tuple[int, int]]  # None is the point at infinity.
SEED = 8572


class LCG:
    """Deterministic linear congruential generator for reproducible scalars."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def bits(self, nbits: int) -> int:
        out = 0
        produced = 0
        while produced < nbits:
            self.state = (6364136223846793005 * self.state + 1) & 0xFFFFFFFFFFFFFFFF
            take = min(32, nbits - produced)
            out = (out << take) | (self.state >> (32 - take) if take < 32 else self.state & 0xFFFFFFFF)
            produced += take
        return out

    def scalar(self, modulus: int = N) -> int:
        while True:
            x = self.bits(256) % modulus
            if x != 0:
                return x


def inv_mod(x: int, m: int) -> int:
    return pow(x % m, -1, m)


def is_on_curve(pt: Point) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def affine_add(p1: Point, p2: Point) -> Point:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv_mod(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv_mod((x2 - x1) % P, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def affine_neg(pt: Point) -> Point:
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % P)


def scalar_mul(k: int, pt: Point) -> Point:
    if pt is None:
        return None
    k %= N
    if k == 0:
        return None
    # Jacobian double-and-add for speed; convert back to affine.
    rx, ry, rz = 0, 1, 0  # infinity in Jacobian: Z = 0
    qx, qy, qz = pt[0], pt[1], 1
    while k:
        if k & 1:
            rx, ry, rz = jac_add(rx, ry, rz, qx, qy, qz)
        qx, qy, qz = jac_double(qx, qy, qz)
        k >>= 1
    return jac_to_affine(rx, ry, rz)


def jac_double(x: int, y: int, z: int) -> Tuple[int, int, int]:
    if z == 0 or y == 0:
        return (0, 1, 0)
    ysq = (y * y) % P
    s = (4 * x * ysq) % P
    m = (3 * x * x + A * pow(z, 4, P)) % P
    nx = (m * m - 2 * s) % P
    ny = (m * (s - nx) - 8 * ysq * ysq) % P
    nz = (2 * y * z) % P
    return (nx, ny, nz)


def jac_add(x1: int, y1: int, z1: int, x2: int, y2: int, z2: int) -> Tuple[int, int, int]:
    if z1 == 0:
        return (x2, y2, z2)
    if z2 == 0:
        return (x1, y1, z1)
    z1z1 = (z1 * z1) % P
    z2z2 = (z2 * z2) % P
    u1 = (x1 * z2z2) % P
    u2 = (x2 * z1z1) % P
    s1 = (y1 * z2 * z2z2) % P
    s2 = (y2 * z1 * z1z1) % P
    if u1 == u2:
        if s1 != s2:
            return (0, 1, 0)
        return jac_double(x1, y1, z1)
    h = (u2 - u1) % P
    r = (s2 - s1) % P
    h2 = (h * h) % P
    h3 = (h * h2) % P
    nx = (r * r - h3 - 2 * u1 * h2) % P
    ny = (r * (u1 * h2 - nx) - s1 * h3) % P
    nz = (h * z1 * z2) % P
    return (nx, ny, nz)


def jac_to_affine(x: int, y: int, z: int) -> Point:
    if z == 0:
        return None
    zinv = inv_mod(z, P)
    zinv2 = (zinv * zinv) % P
    xa = (x * zinv2) % P
    ya = (y * zinv2 * zinv) % P
    return (xa, ya)


def point_eq(p1: Point, p2: Point) -> bool:
    return p1 == p2


def encode_point(pt: Point) -> bytes:
    if pt is None:
        return b"\x00" * 33
    x, y = pt
    prefix = b"\x02" if y % 2 == 0 else b"\x03"
    return prefix + x.to_bytes(32, "big")


def hash_challenge(*parts: bytes) -> int:
    h = hashlib.sha256()
    for part in parts:
        h.update(part)
    return int.from_bytes(h.digest(), "big") % N


def pedersen(v: int, r: int, g: Point, h: Point) -> Point:
    return affine_add(scalar_mul(v, g), scalar_mul(r, h))


def vector_commit(v1: int, v2: int, r: int, g: Point, h: Point, k: Point) -> Point:
    return affine_add(affine_add(scalar_mul(v1, g), scalar_mul(v2, h)), scalar_mul(r, k))


def hash_to_curve(label: bytes) -> Point:
    """Try-and-increment map onto secp256k1. Independent of the trapdoor."""
    counter = 0
    while True:
        digest = hashlib.sha256(label + counter.to_bytes(4, "big")).digest()
        x = int.from_bytes(digest, "big") % P
        rhs = (pow(x, 3, P) + B) % P
        y = pow(rhs, (P + 1) // 4, P)  # p % 4 == 3
        if (y * y) % P == rhs:
            if y % 2 == 1:
                y = P - y
            pt = (x, y)
            if is_on_curve(pt) and scalar_mul(N, pt) is None:
                return pt
        counter += 1


def dleq_prove(x: int, g: Point, h: Point, rng: LCG) -> dict:
    a = scalar_mul(x, g)
    b = scalar_mul(x, h)
    k = rng.scalar()
    r1 = scalar_mul(k, g)
    r2 = scalar_mul(k, h)
    c = hash_challenge(
        b"DLEQ-secp256k1",
        encode_point(g),
        encode_point(h),
        encode_point(a),
        encode_point(b),
        encode_point(r1),
        encode_point(r2),
    )
    s = (k + c * x) % N
    return {"A": a, "B": b, "R1": r1, "R2": r2, "c": c, "s": s}


def dleq_verify(g: Point, h: Point, proof: dict) -> bool:
    a, b = proof["A"], proof["B"]
    r1, r2 = proof["R1"], proof["R2"]
    c, s = proof["c"], proof["s"]
    if not all(is_on_curve(pt) for pt in (g, h, a, b, r1, r2)):
        return False
    c2 = hash_challenge(
        b"DLEQ-secp256k1",
        encode_point(g),
        encode_point(h),
        encode_point(a),
        encode_point(b),
        encode_point(r1),
        encode_point(r2),
    )
    if c2 != c:
        return False
    left1 = scalar_mul(s, g)
    right1 = affine_add(r1, scalar_mul(c, a))
    left2 = scalar_mul(s, h)
    right2 = affine_add(r2, scalar_mul(c, b))
    return point_eq(left1, right1) and point_eq(left2, right2)


def main() -> None:
    t0 = time.perf_counter()
    g = (GX, GY)
    assert is_on_curve(g)
    assert scalar_mul(N, g) is None

    rng = LCG(SEED)
    trapdoor = rng.scalar()
    h = scalar_mul(trapdoor, g)
    k_gen = hash_to_curve(b"ECDLP-T-8572-vector-K")
    assert is_on_curve(h) and is_on_curve(k_gen)
    assert not point_eq(h, g) and not point_eq(k_gen, g) and not point_eq(k_gen, h)

    homo_ok = 0
    for _ in range(100):
        v1, r1 = rng.scalar(), rng.scalar()
        v2, r2 = rng.scalar(), rng.scalar()
        c1 = pedersen(v1, r1, g, h)
        c2 = pedersen(v2, r2, g, h)
        left = affine_add(c1, c2)
        right = pedersen((v1 + v2) % N, (r1 + r2) % N, g, h)
        if point_eq(left, right):
            homo_ok += 1

    vec_homo_ok = 0
    for _ in range(100):
        a1, b1, r1 = rng.scalar(), rng.scalar(), rng.scalar()
        a2, b2, r2 = rng.scalar(), rng.scalar(), rng.scalar()
        c1 = vector_commit(a1, b1, r1, g, h, k_gen)
        c2 = vector_commit(a2, b2, r2, g, h, k_gen)
        left = affine_add(c1, c2)
        right = vector_commit((a1 + a2) % N, (b1 + b2) % N, (r1 + r2) % N, g, h, k_gen)
        if point_eq(left, right):
            vec_homo_ok += 1

    extract_ok = 0
    hide_ok = 0
    for _ in range(50):
        v, r = rng.scalar(), rng.scalar()
        c = pedersen(v, r, g, h)
        v_prime = rng.scalar()
        while v_prime == v:
            v_prime = rng.scalar()
        # Opening to v' using trapdoor x: r' = r + (v - v') * x^{-1} mod n
        r_prime = (r + (v - v_prime) * inv_mod(trapdoor, N)) % N
        opened = pedersen(v_prime, r_prime, g, h)
        if point_eq(opened, c):
            hide_ok += 1
        extracted = ((v - v_prime) * inv_mod((r_prime - r) % N, N)) % N
        if extracted == trapdoor and point_eq(scalar_mul(extracted, g), h):
            extract_ok += 1

    honest_ok = 0
    tamper_reject = 0
    n_dleq = 50
    for i in range(n_dleq):
        x = rng.scalar()
        proof = dleq_prove(x, g, h, rng)
        if dleq_verify(g, h, proof):
            honest_ok += 1
        tampered = dict(proof)
        if i % 2 == 0:
            tampered["s"] = (proof["s"] + 1) % N
        else:
            tampered["B"] = affine_add(proof["B"], g)
            # Recompute challenge so the tamper is on the statement, not a stale hash.
            tampered["c"] = hash_challenge(
                b"DLEQ-secp256k1",
                encode_point(g),
                encode_point(h),
                encode_point(tampered["A"]),
                encode_point(tampered["B"]),
                encode_point(tampered["R1"]),
                encode_point(tampered["R2"]),
            )
        if not dleq_verify(g, h, tampered):
            tamper_reject += 1

    elapsed = time.perf_counter() - t0
    result = {
        "ok": (
            homo_ok == 100
            and vec_homo_ok == 100
            and hide_ok == 50
            and extract_ok == 50
            and honest_ok == n_dleq
            and tamper_reject == n_dleq
            and elapsed < 60.0
        ),
        "seed": SEED,
        "curve": "secp256k1",
        "homomorphism_pairs": homo_ok,
        "vector_homomorphism_pairs": vec_homo_ok,
        "hiding_openings": hide_ok,
        "trapdoor_extractions": extract_ok,
        "dleq_honest_accepts": honest_ok,
        "dleq_tamper_rejects": tamper_reject,
        "elapsed_s": round(elapsed, 4),
        "trapdoor_bits": trapdoor.bit_length(),
    }
    print(json.dumps(result, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
