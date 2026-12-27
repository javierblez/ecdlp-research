#!/usr/bin/env python3
"""Verify the Legendre-to-short-Weierstrass discriminant identity over finite prime fields.

For E_lam : y^2 = x(x-1)(x-lam) over a field K with 3 != 0, the birational
translation x = X + (1+lam)/3 gives short Weierstrass form y^2 = X^3 + aX + b
with
    legA(lam) = -(lam^2 - lam + 1) / 3
    legB(lam) = (lam + 1) * (-2*lam^2 + 5*lam - 2) / 27

This script verifies 4 * legA^3 + 27 * legB^2 = -lam^2 * (lam - 1)^2
over several finite prime fields F_p (p != 3) using modular arithmetic, and
also over QQ using exact rational arithmetic.
"""

from fractions import Fraction


def mod_inv(a, p):
    """Modular inverse of a mod p (p prime, a not divisible by p)."""
    return pow(a % p, p - 2, p)


def legA_modp(lam, p):
    """legA(lam) in F_p."""
    inv3 = mod_inv(3, p)
    return (-(lam * lam - lam + 1) % p) * inv3 % p


def legB_modp(lam, p):
    """legB(lam) in F_p."""
    inv27 = mod_inv(27, p)
    return ((lam + 1) * (-2 * lam * lam + 5 * lam - 2) % p) * inv27 % p


def verify_q(lam):
    """Check the identity over QQ using exact rational arithmetic."""
    a = legA_frac(lam)
    b = legB_frac(lam)
    lhs = 4 * a**3 + 27 * b**2
    rhs = -(lam * lam * (lam - 1) * (lam - 1))
    return lhs == rhs


def legA_frac(lam):
    return -(lam * lam - lam + 1) / 3


def legB_frac(lam):
    return (lam + 1) * (-2 * lam * lam + 5 * lam - 2) / 27


def verify_modp(lam, p):
    """Check the identity in F_p using modular arithmetic."""
    a = legA_modp(lam, p)
    b = legB_modp(lam, p)
    lhs = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    rhs = (-(lam * lam * (lam - 1) * (lam - 1))) % p
    return lhs == rhs


def main():
    ok = True

    # Over QQ with several rational values
    for lam in [Fraction(0), Fraction(1), Fraction(2), Fraction(3),
                Fraction(-1), Fraction(1, 2), Fraction(7, 3),
                Fraction(-5, 2)]:
        if not verify_q(lam):
            print(f"FAIL over QQ: lam={lam}")
            ok = False

    # Over prime fields F_p for p != 3
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 101, 1009]:
        for lam in range(p):
            if not verify_modp(lam, p):
                print(f"FAIL over F_{p}: lam={lam}")
                ok = False

    if ok:
        print({"ok": True, "checked": "QQ + F_p for p in [5,7,11,13,17,19,23,29,31,101,1009]"})
    else:
        print({"ok": False})
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
