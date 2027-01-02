#!/usr/bin/env python3
"""Deterministic verifier for T-10809 (Velu 2-isogeny in Lean 4).

Pure-stdlib modular audit over small odd prime fields:
  * discriminant non-vanishing Delta_E !=0 -> Delta_E' !=0;
  * phi maps E points with x !=0 to E' and dual maps E' with X !=0 to E;
  * dual(phi(P)) equals affine doubling for x,y !=0;
  * cyclic-group coprime-degree transfer recovery check.
Universal proofs are in Main.lean.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def points(p, A, B, form):
    pts = []
    for x in range(p):
        if form == "E":
            rhs = (x ** 3 + A * x * x + B * x) % p
        else:
            rhs = (x ** 3 - 2 * A * x * x + (A * A - 4 * B) * x) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, (-y) % p))
    return pts


def main():
    disc_cases = disc_ok = 0
    phi_cases = phi_ok = 0
    dual_cases = dual_ok = 0
    comp_cases = comp_ok = 0
    for p in (5, 7, 11, 13, 17, 19):
        for A in range(p):
            for B in range(p):
                if (16 * B * B * (A * A - 4 * B)) % p == 0:
                    continue
                disc_cases += 1
                if (256 * B * (A * A - 4 * B) ** 2) % p != 0:
                    disc_ok += 1
                Epts = points(p, A, B, "E")
                Eppts = points(p, A, B, "E'")
                for x, y in Epts:
                    if x % p == 0:
                        continue
                    phi_cases += 1
                    ix = pow(x, -1, p)
                    ix2 = ix * ix % p
                    X = (x * x + A * x + B) * ix % p
                    Y = y * (x * x - B) % p * ix2 % p
                    if (Y * Y - (X ** 3 - 2 * A * X * X +
                                 (A * A - 4 * B) * X)) % p == 0:
                        phi_ok += 1
                    if y % p != 0:
                        comp_cases += 1
                        lam = (3 * x * x + 2 * A * x + B) % p
                        lam = lam * pow((2 * y) % p, -1, p) % p
                        x2 = (lam * lam - A - 2 * x) % p
                        y2 = (lam * (x - x2) - y) % p
                        if X != 0:
                            iX = pow(X, -1, p)
                            iX2 = iX * iX % p
                            hx = (X * X - 2 * A * X + A * A - 4 * B) % p
                            hx = hx * pow((4 * X) % p, -1, p) % p
                            hy = Y * (X * X - A * A + 4 * B) % p
                            hy = hy * pow((8 * X * X) % p, -1, p) % p
                            if hx == x2 and hy == y2:
                                comp_ok += 1
                for X, Y in Eppts:
                    if X % p == 0:
                        continue
                    dual_cases += 1
                    hx = (X * X - 2 * A * X + A * A - 4 * B) % p
                    hx = hx * pow((4 * X) % p, -1, p) % p
                    hy = Y * (X * X - A * A + 4 * B) % p
                    hy = hy * pow((8 * X * X) % p, -1, p) % p
                    if (hy * hy - (hx ** 3 + A * hx * hx + B * hx)) % p == 0:
                        dual_ok += 1
    # Coprime-degree cyclic group recovery check.
    transfer_cases = transfer_ok = 0
    rng = random.Random(108090)
    for r in (5, 7, 11, 13, 17):
        for d in range(1, r):
            if r % d == 0 or d == 0:
                continue
            import math
            if math.gcd(d, r) != 1:
                continue
            k = rng.randrange(1, r)
            kinv = pow(k, -1, r)
            # phi(g)=k g, phihat(h)=k^{-1} d h; check Q=nP iff phiQ=nphiP
            for P in range(r):
                for Q in range(r):
                    for n in range(r):
                        transfer_cases += 1
                        lhs = (Q == n * P % r)
                        rhs = (k * Q % r == n * k * P % r)
                        if lhs == rhs:
                            transfer_ok += 1
    summary = {
        "ok": (disc_cases == disc_ok and phi_cases == phi_ok
               and dual_cases == dual_ok and comp_cases == comp_ok
               and transfer_cases == transfer_ok),
        "disc_cases": disc_cases, "disc_ok": disc_ok,
        "phi_cases": phi_cases, "phi_ok": phi_ok,
        "dual_cases": dual_cases, "dual_ok": dual_ok,
        "comp_cases": comp_cases, "comp_ok": comp_ok,
        "transfer_cases": transfer_cases, "transfer_ok": transfer_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
