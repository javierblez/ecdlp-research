#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for CocksPinchAndKSS18.lean (Library #47)."""
import json
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def check_cocks_pinch_k5():
    # Cocks-Pinch j = 0 (D = 3) with k = 5 over prime r = 61 (61 ≡ 1 mod 5 and 61 ≡ 1 mod 3)!
    r = 61
    assert is_prime(r) and (r - 1) % 15 == 0
    # Find primitive 5th root of unity z and s with s^2 = -3 mod 61
    z = next(g for g in range(2, r) if pow(g, 5, r) == 1 and g != 1)
    s = next(x for x in range(1, r) if (x * x + 3) % r == 0)
    t0 = (z + 1) % r
    y0 = ((z - 1) * pow(s, -1, r)) % r
    found = None
    for m in range(1, 50):
        t = t0
        y = y0 + m * r
        if (t - y) % 2 != 0:
            continue
        assert (t * t + 3 * y * y) % 4 == 0
        p = (t * t + 3 * y * y) // 4
        if is_prime(p):
            assert 4 * p - t * t == 3 * y * y
            assert (p + 1 - t) % r == 0
            assert p % r == z and pow(p, 5, r) == 1 and p % r != 1
            found = {"r": r, "k": 5, "p": p, "z": z, "passed": True}
            break
    assert found is not None
    return found


def check_kss18():
    found = None
    for k in range(1, 500):
        for kk in (k, -k):
            v = 3 * kk + 2
            r = 343 * v**6 + 37 * v**3 + 1
            t = 343 * v**4 + 16 * v + 1
            h = 343 * (21 * kk**2 + 33 * kk + 13)
            p = h * r + t - 1
            y = 46305 * kk**4 + 129654 * kk**3 + 135828 * kk**2 + 63206 * kk + 11051
            assert p + 1 - t == h * r
            assert 4 * p - t * t == 3 * y * y
            assert (p**6 - p**3 + 1) % r == 0
            if p > 0 and is_prime(r) and is_prime(p):
                assert pow(p, 18, r) == 1 and pow(p, 9, r) == r - 1 and pow(p, 6, r) != 1
                found = {"k": kk, "v": v, "p_bits": p.bit_length(), "r_bits": r.bit_length(), "passed": True}
                break
        if found:
            break
    assert found is not None
    return found


def check_bls48():
    found = None
    for k in range(1, 2000):
        for kk in (k, -k):
            u = 3 * kk + 1
            r = u**16 - u**8 + 1
            h = 3 * kk**2
            p = h * r + u
            t = u + 1
            y = kk * (2 * u**8 - 1)
            lam = u**8 - 1
            assert p + 1 - t == h * r
            assert 4 * p - t * t == 3 * y * y
            assert lam * lam + lam + 1 == r
            assert (p**16 - p**8 + 1) % r == 0
            if p > 0 and is_prime(r) and is_prime(p):
                assert pow(p, 48, r) == 1 and pow(p, 24, r) == r - 1 and pow(p, 16, r) != 1
                found = {"k": kk, "u": u, "p_bits": p.bit_length(), "r_bits": r.bit_length(), "passed": True}
                break
        if found:
            break
    assert found is not None
    return found


def check_mnt4_mnt6():
    mnt4_ok, mnt6_ok = None, None
    for u in range(2, 200):
        p4, t4, r4 = u**2 + u + 1, u + 1, u**2 + 1
        if mnt4_ok is None and is_prime(p4) and is_prime(r4):
            assert p4 + 1 - t4 == r4 and pow(p4, 4, r4) == 1 and pow(p4, 2, r4) == r4 - 1
            mnt4_ok = {"u": u, "p": p4, "r": r4}
        p6, t6, r6 = 4 * u**2 + 1, 1 - 2 * u, 4 * u**2 + 2 * u + 1
        if mnt6_ok is None and is_prime(p6) and is_prime(r6):
            assert p6 + 1 - t6 == r6 and pow(p6, 6, r6) == 1 and pow(p6, 3, r6) == r6 - 1
            mnt6_ok = {"u": u, "p": p6, "r": r6}
    assert mnt4_ok and mnt6_ok
    return {"mnt4": mnt4_ok, "mnt6": mnt6_ok, "passed": True}


def main():
    t0 = time.perf_counter()
    r_cp = check_cocks_pinch_k5()
    r_kss = check_kss18()
    r_bls48 = check_bls48()
    r_mnt = check_mnt4_mnt6()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "cocks_pinch_k5": r_cp,
        "kss18_certified": r_kss,
        "bls48_certified": r_bls48,
        "mnt4_mnt6": r_mnt,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
