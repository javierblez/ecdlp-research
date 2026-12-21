#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for IcartAndElligatorEncoding (Library #51)."""
import json
import time


def is_square(x, p):
    if x % p == 0:
        return True
    return pow(x, (p - 1) // 2, p) == 1


def main():
    t0 = time.perf_counter()

    # 1. Exhaustive Icart verification on F_p with p = 101 = 3*33 + 2 (j = 0: y^2 = x^3 + 7, & general y^2 = x^3 + 5x + 7)
    p1 = 101
    k1 = (p1 - 2) // 3
    e1 = 2 * k1 + 1
    assert p1 == 3 * k1 + 2

    # Cube-root bijection across all 101 elements
    for x in range(p1):
        c = pow(x, e1, p1)
        assert pow(c, 3, p1) == x
        assert pow(pow(x, 3, p1), e1, p1) == x

    # General Icart on y^2 = x^3 + 5x + 7 (a = 5, b = 7) for all u != 0
    a, b = 5, 7
    inv3, inv6, inv27 = pow(3, -1, p1), pow(6, -1, p1), pow(27, -1, p1)
    gen_fibers = {}
    for u in range(1, p1):
        v = ((3 * a - pow(u, 4, p1)) * pow(6 * u, -1, p1)) % p1
        t = pow((v * v - b - pow(u, 6, p1) * inv27) % p1, e1, p1)
        x = (t + u * u * inv3) % p1
        y = (u * x + v) % p1
        assert (y * y - (x * x * x + a * x + b)) % p1 == 0
        gen_fibers[(x, y)] = gen_fibers.get((x, y), 0) + 1
    max_gen_fiber = max(gen_fibers.values())
    assert max_gen_fiber <= 4

    # Total j = 0 Icart on y^2 = x^3 + 7 for ALL u in F_101 (including u = 0)
    inv108 = pow(108, -1, p1)
    j0_fibers = {}
    j0_map = {}
    for u in range(p1):
        t = pow((-pow(u, 6, p1) * inv108 - b) % p1, e1, p1)
        x = (t + u * u * inv3) % p1
        y = (u * x - pow(u, 3, p1) * inv6) % p1
        assert (y * y - (x * x * x + b)) % p1 == 0
        j0_map[u] = (x, y)
        j0_fibers[(x, y)] = j0_fibers.get((x, y), 0) + 1
    # Anti-symmetry f(-u) = (x(u), -y(u))
    for u in range(p1):
        x1, y1 = j0_map[u]
        x2, y2 = j0_map[(-u) % p1]
        assert x1 == x2 and (y1 + y2) % p1 == 0
    max_j0_fiber = max(j0_fibers.values())
    j0_img_card = len(j0_fibers)
    j0_coll_sum = sum(c * c for c in j0_fibers.values())
    assert max_j0_fiber <= 3
    assert p1 <= 3 * j0_img_card
    assert j0_coll_sum <= 3 * p1

    # 2. Exhaustive Elligator-2 verification on Montgomery curve y^2 = x^3 + 4x^2 + x over F_103 (u_ns = 5 non-square)
    p2 = 103
    A, B, u_ns = 4, 1, 5
    assert not is_square(u_ns, p2)
    ell2_hits = 0
    ell2_inversions = 0
    for r in range(p2):
        den = (1 + u_ns * r * r) % p2
        if den == 0:
            continue
        v = (-A * pow(den, -1, p2)) % p2
        x2 = (-v - A) % p2
        rhs_v = (v * v * v + A * v * v + B * v) % p2
        rhs_x2 = (x2 * x2 * x2 + A * x2 * x2 + B * x2) % p2
        assert rhs_x2 == (u_ns * r * r * rhs_v) % p2
        sq_v, sq_x2 = is_square(rhs_v, p2), is_square(rhs_x2, p2)
        assert sq_v or sq_x2
        ell2_hits += 1
        if v != 0:
            assert (r * r) % p2 == (-(v + A) * pow(u_ns * v, -1, p2)) % p2
            ell2_inversions += 1
        if (x2 + A) % p2 != 0:
            assert (r * r) % p2 == (-x2 * pow(u_ns * (x2 + A), -1, p2)) % p2

    # 3. j = 0 G_6 orbit preservation over F_109 (p = 1 mod 3, omega^2 + omega + 1 = 0)
    p3 = 109
    omega = next(w for w in range(2, p3) if (w * w + w + 1) % p3 == 0)
    # Point on y^2 = x^3 + 7 mod 109
    pt_g6 = next((x, y) for x in range(1, p3) for y in range(1, p3) if (y * y - (x ** 3 + 7)) % p3 == 0)
    gx, gy = pt_g6
    orbit = [((pow(omega, i, p3) * gx) % p3, (s * gy) % p3) for i in range(3) for s in (1, -1)]
    assert len(set(orbit)) == 6
    for ox, oy in orbit:
        assert (oy * oy - (ox ** 3 + 7)) % p3 == 0

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "icart_p": p1,
        "icart_gen_max_fiber": max_gen_fiber,
        "icart_j0_max_fiber": max_j0_fiber,
        "icart_j0_image_card": j0_img_card,
        "icart_j0_coll_sum": j0_coll_sum,
        "elligator2_p": p2,
        "elligator2_hits": ell2_hits,
        "elligator2_inversions_ok": ell2_inversions,
        "g6_orbit_size": len(set(orbit)),
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
