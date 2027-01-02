#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11200 (Velu 3-isogeny, Fricke w3,
and level-3 modular polynomial Phi_3).

Checks over finite fields F_p:
  * discriminants Delta(E_{u,v}) = v^3(u^3-27v) and
    Delta(E'_{u,v}) = v(u^3-27v)^3 via general Weierstrass invariants;
  * phi maps all E_{u,v} points with x != 0 into E'_{u,v};
  * j invariants via c4^3/Delta match explicit u,v formulas and the
    Hauptmodul formulas jE_s(s)=(s+27)(s+3)^3/s and
    jEp_s(s)=(s+27)(s+243)^3/s^3;
  * Fricke w3(s)=729/s involution and jE_s(w3(s))=jEp_s(s) (for p>3);
  * Phi_3(jE_s(s),jEp_s(s))=0 and Phi_3(0,0)=0.
Also checks exact rational identities over Q with Fraction arithmetic.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
from fractions import Fraction

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
UV_CANDIDATES = ((0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (2, 3),
                 (3, 1), (3, 2))


def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv_mod(b, p) % p


def curveE(u, v, x, y, p):
    return (y * y + u * x * y + v * y - x ** 3) % p == 0


def curveEp(u, v, X, Y, p):
    return (Y * Y + u * X * Y + v * Y -
            (X ** 3 - 5 * u * v * X - u ** 3 * v - 7 * v * v)) % p == 0


def phi_point(u, v, x, y, p):
    X = (x + u * v * inv_mod(x, p) +
         v * v * inv_mod(x * x % p, p)) % p
    x2 = x * x % p
    x3 = x2 * x % p
    Y = (y - v * v * (2 * y + u * x + v) * inv_mod(x3, p) -
         u * v * (u * x + y + v) * inv_mod(x2, p)) % p
    return X, Y


def invariants(p, a1, a2, a3, a4, a6):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 +
            9 * b2 * b4 * b6) % p
    return c4, disc


def j_from_c4_disc(c4, disc, p):
    return div(pow(c4, 3, p), disc, p)


def jE_s_mod(s, p):
    return div((s + 27) * pow(s + 3, 3, p), s, p)


def jEp_s_mod(s, p):
    return div((s + 27) * pow(s + 243, 3, p), pow(s, 3, p), p)


def phi3_mod(X, Y, p):
    return (pow(X, 4, p) + pow(Y, 4, p) -
            pow(X, 3, p) * pow(Y, 3, p) +
            2232 * (pow(X, 3, p) * Y * Y + X * X * pow(Y, 3, p)) -
            1069956 * (pow(X, 3, p) * Y + X * pow(Y, 3, p)) +
            36864000 * (pow(X, 3, p) + pow(Y, 3, p)) +
            2587918086 * X * X * Y * Y +
            8900222976000 * (X * X * Y + X * Y * Y) +
            452984832000000 * (X * X + Y * Y) -
            770845966336000000 * X * Y +
            1855425871872000000000 * (X + Y)) % p


def jE_uv_q(u, v):
    return Fraction(u ** 3 * (u ** 3 - 24 * v) ** 3,
                    v ** 3 * (u ** 3 - 27 * v))


def jEp_uv_q(u, v):
    return Fraction(u ** 3 * (u ** 3 + 216 * v) ** 3,
                    v * (u ** 3 - 27 * v) ** 3)


def jE_s_q(s):
    return (s + 27) * (s + 3) ** 3 / s


def jEp_s_q(s):
    return (s + 27) * (s + 243) ** 3 / s ** 3


def phi3_q(X, Y):
    return (X ** 4 + Y ** 4 - X ** 3 * Y ** 3
            + 2232 * (X ** 3 * Y ** 2 + X ** 2 * Y ** 3)
            - 1069956 * (X ** 3 * Y + X * Y ** 3)
            + 36864000 * (X ** 3 + Y ** 3)
            + 2587918086 * X ** 2 * Y ** 2
            + 8900222976000 * (X ** 2 * Y + X * Y ** 2)
            + 452984832000000 * (X ** 2 + Y ** 2)
            - 770845966336000000 * X * Y
            + 1855425871872000000000 * (X + Y))


def main():
    fields = set()
    configs = 0
    phi_checks = 0
    disc_checks = 0
    j_checks = 0
    fricke_checks = 0
    phi3_field_checks = 0
    points_E = 0
    violations = 0
    for p in PRIMES:
        fields.add(p)
        for u0, v0 in UV_CANDIDATES:
            u = u0 % p
            v = v0 % p
            if v == 0:
                continue
            disc_u = (pow(u, 3, p) - 27 * v) % p
            if disc_u == 0:
                continue
            configs += 1
            disc_checks += 1
            c4E, discE = invariants(p, u, 0, v, 0, 0)
            c4Ep, discEp = invariants(
                p, u, 0, v, (-5 * u * v) % p,
                (-pow(u, 3, p) * v - 7 * v * v) % p)
            if discE != pow(v, 3, p) * disc_u % p:
                violations += 1
            if discEp != v * pow(disc_u, 3, p) % p:
                violations += 1
            if discE == 0 or discEp == 0:
                violations += 1
            s = disc_u * inv_mod(v, p) % p
            if s == 0:
                violations += 1
            jE = j_from_c4_disc(c4E, discE, p)
            jEp = j_from_c4_disc(c4Ep, discEp, p)
            j_checks += 1
            if jE != jE_s_mod(s, p) or jEp != jEp_s_mod(s, p):
                violations += 1
            if (jE != div(pow(u, 3, p) * pow((pow(u, 3, p) - 24 * v) % p, 3, p),
                          pow(v, 3, p) * disc_u, p) or
                    jEp != div(pow(u, 3, p) * pow((pow(u, 3, p) + 216 * v) % p, 3, p),
                               v * pow(disc_u, 3, p), p)):
                violations += 1
            # Enumerate E points and check phi maps x != 0 points to E'.
            for x in range(p):
                for y in range(p):
                    if not curveE(u, v, x, y, p):
                        continue
                    points_E += 1
                    if x % p == 0:
                        continue
                    X, Y = phi_point(u, v, x, y, p)
                    phi_checks += 1
                    if not curveEp(u, v, X, Y, p):
                        violations += 1
            # Fricke involution requires 3 != 0 in the field.
            if p != 3:
                w = div(729, s, p)
                if div(729, w, p) != s:
                    violations += 1
                if jE_s_mod(w, p) != jEp_s_mod(s, p):
                    violations += 1
                fricke_checks += 1
            phi3_field_checks += 1
            if phi3_mod(jE_s_mod(s, p), jEp_s_mod(s, p), p) != 0:
                violations += 1
            if phi3_mod(0, 0, p) != 0:
                violations += 1
    rational_checks = 0
    rational_phi3 = 0
    rational_fricke = 0
    for u in range(-3, 4):
        for v in range(-3, 4):
            if v == 0 or u ** 3 - 27 * v == 0:
                continue
            s = Fraction(u ** 3 - 27 * v, v)
            rational_checks += 1
            jE = jE_uv_q(u, v)
            jEp = jEp_uv_q(u, v)
            if jE != jE_s_q(s) or jEp != jEp_s_q(s):
                violations += 1
            rational_phi3 += 1
            if phi3_q(jE_s_q(s), jEp_s_q(s)) != 0:
                violations += 1
            if s != 0:
                w = Fraction(729, 1) / s
                rational_fricke += 1
                if Fraction(729, 1) / w != s or jE_s_q(w) != jEp_s_q(s):
                    violations += 1
            if phi3_q(Fraction(0), Fraction(0)) != 0:
                violations += 1
    out = {
        "task": "T-11200",
        "ok": violations == 0,
        "fields_tested": len(fields),
        "configs_tested": configs,
        "points_E_enumerated": points_E,
        "discriminant_checks": disc_checks,
        "phi_map_checks": phi_checks,
        "j_invariant_checks": j_checks,
        "fricke_field_checks": fricke_checks,
        "phi3_field_checks": phi3_field_checks,
        "rational_config_checks": rational_checks,
        "rational_fricke_checks": rational_fricke,
        "rational_phi3_checks": rational_phi3,
        "char3_fricke_skipped": True,
        "violations": violations,
    }
    print("T-11200 Velu 3-isogeny Fricke w3 and Phi_3 verifier")
    print(f"fields={len(fields)} configs={configs} phi={phi_checks} "
          f"j={j_checks} fricke={fricke_checks} phi3={phi3_field_checks} "
          f"rational={rational_checks} violations={violations} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
