#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7436 (Montgomery-to-Edwards birational map).

Verifies the exact Curve25519 <-> Ed25519 birational group isomorphism with
scaling factor c = sqrt(-486664) mod p, on 100 random point pairs, including
inverse map checks and [k]Phi(P) = Phi([k]P) ECDLP transfer.
"""
from __future__ import annotations

import json
import random
import time

P = 2 ** 255 - 19
A = 486662
B = 1
ED_A = (-1) % P
ED_D = (-121665 * pow(121666, -1, P)) % P


def sqrt_mod(a: int) -> int | None:
    a %= P
    if a == 0:
        return 0
    if pow(a, (P - 1) // 2, P) != 1:
        return None
    x = pow(a, (P + 3) // 8, P)
    if x * x % P != a:
        x = x * pow(2, (P - 1) // 4, P) % P
    return x if x * x % P == a else None


def mont_on_curve(Pt) -> bool:
    u, v = Pt
    return (v * v - (u ** 3 + A * u * u + u)) % P == 0


def ed_on_curve(Pt) -> bool:
    x, y = Pt
    return (ED_A * x * x + y * y - 1 - ED_D * x * x * y * y) % P == 0


def mont_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    u1, v1 = Pt
    u2, v2 = Qt
    if u1 == u2:
        if (v1 + v2) % P == 0:
            return None
        m = (3 * u1 * u1 + 2 * A * u1 + 1) * pow(2 * v1, -1, P) % P
    else:
        m = (v2 - v1) * pow(u2 - u1, -1, P) % P
    u3 = (m * m - A - u1 - u2) % P
    v3 = (m * (u1 - u3) - v1) % P
    return u3, v3


def mont_mul(k: int, Pt):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = mont_add(R, Q)
        Q = mont_add(Q, Q)
        k >>= 1
    return R


def ed_add(Pt, Qt):
    x1, y1 = Pt
    x2, y2 = Qt
    t = x1 * x2 * y1 * y2 % P
    dx = (1 + ED_D * t) % P
    dy = (1 - ED_D * t) % P
    assert dx != 0 and dy != 0
    x3 = (x1 * y2 + y1 * x2) * pow(dx, -1, P) % P
    y3 = (y1 * y2 - ED_A * x1 * x2) * pow(dy, -1, P) % P
    return x3, y3


def ed_mul(k: int, Pt):
    R = (0, 1)
    Q = Pt
    while k:
        if k & 1:
            R = ed_add(R, Q)
        Q = ed_add(Q, Q)
        k >>= 1
    return R


def sample_mont_points(rng: random.Random, count: int):
    pts = []
    tries = 0
    while len(pts) < count and tries < count * 200 + 1000:
        tries += 1
        u = rng.randrange(2, P - 1)
        rhs = (u ** 3 + A * u * u + u) % P
        v = sqrt_mod(rhs)
        if v is None or v == 0:
            continue
        for vv in (v, (-v) % P):
            Pt = (u, vv)
            if mont_on_curve(Pt) and Pt not in pts:
                pts.append(Pt)
                if len(pts) >= count:
                    break
    assert len(pts) == count
    return pts


def main() -> None:
    t0 = time.time()
    c = sqrt_mod(-A - 2)
    assert c is not None and c * c % P == (-(A + 2)) % P
    # Curve25519 -> Ed25519 scaling map.
    def phi(M):
        u, v = M
        x = c * u * pow(v, -1, P) % P
        y = (u - 1) * pow((u + 1) % P, -1, P) % P
        return x, y
    def psi(E):
        x, y = E
        u = (1 + y) * pow((1 - y) % P, -1, P) % P
        v = c * u * pow(x, -1, P) % P
        return u, v

    rng = random.Random(7436)
    mont_pts = sample_mont_points(rng, 40)
    ed_pts = []
    for M in mont_pts:
        E = phi(M)
        assert ed_on_curve(E)
        assert psi(E) == M
        ed_pts.append(E)
    # 100 random point pairs: exact homomorphism and inverse map.
    pairs_checked = 0
    while pairs_checked < 100:
        M1 = rng.choice(mont_pts)
        M2 = rng.choice(mont_pts)
        Msum = mont_add(M1, M2)
        if Msum is None:
            continue
        E1, E2 = phi(M1), phi(M2)
        Esum = ed_add(E1, E2)
        assert phi(Msum) == Esum
        assert psi(Esum) == Msum
        pairs_checked += 1
    # 100 random scalar ECDLP transfers.
    scalar_checked = 0
    while scalar_checked < 100:
        M = rng.choice(mont_pts)
        k = rng.randrange(1, 8 * (2 ** 252) + 1)
        Mk = mont_mul(k, M)
        if Mk is None:
            continue
        Ek = ed_mul(k, phi(M))
        assert phi(Mk) == Ek
        assert ed_on_curve(Ek)
        scalar_checked += 1
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "scaling_square_root_verified": True,
        "pairs_checked": pairs_checked,
        "scalar_transfers_checked": scalar_checked,
        "inverse_map_checked": True,
        "curve25519_to_ed25519_checked": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
