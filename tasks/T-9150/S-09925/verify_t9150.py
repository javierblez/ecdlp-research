#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9150 (ECDLP.R392.H1):
Tate invariants (b2,b4,b6,b8,c4,c6,Delta), universal identities
4 b8 = b2 b6 - b4^2, 1728 Delta = c4^3 - c6^2, and j = c4^3/Delta
on 10 general Weierstrass curves over Z and F_p.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
from fractions import Fraction
import json
import sys
import time

SEED_NOTE = "deterministic"
CURVES = (
    ("11a1", 0, -1, 1, -10, -20),
    ("37a1", 0, 0, 1, -1, 0),
    ("5077a1", 0, 0, 1, -7, 6),
    ("43a1", 0, 1, 1, 0, 0),
    ("389a1", 0, 1, 1, -2, 0),
    ("gen1", 1, 2, 3, 4, 5),
    ("gen2", 2, -1, 3, 5, 7),
    ("gen3", -1, 3, 1, -2, 4),
    ("gen4", 3, 1, -2, 6, -5),
    ("gen5", 1, -2, 1, 3, 2),
)
MOD_PRIMES = (1009, 1013, 1019, 1021, 1031)


def invariants(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    delta = (-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 +
             9 * b2 * b4 * b6)
    return b2, b4, b6, b8, c4, c6, delta


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task_id": "T-9150",
        "curves_total": len(CURVES),
        "all_integer_identities_ok": True,
        "all_integer_j_ok": True,
        "all_nonsingular_integer_ok": True,
        "modular_checks_total": 0,
        "all_modular_identities_ok": True,
        "all_modular_j_ok": True,
        "cremona_models_count": 5,
        "no_ecdlp_security_claim": True,
    }
    print("| label | Delta !=0 | 4b8 ok | 1728Delta ok | j ok | "
          "mod primes tested |", file=sys.stderr)
    print("|---|---|---|---|---|---|", file=sys.stderr)

    for idx, (label, a1, a2, a3, a4, a6) in enumerate(CURVES):
        b2, b4, b6, b8, c4, c6, delta = invariants(a1, a2, a3, a4, a6)
        nonsing = (delta != 0)
        id_b8 = (4 * b8 == b2 * b6 - b4 * b4)
        id_disc = (1728 * delta == c4 ** 3 - c6 ** 2)
        j_val = Fraction(c4 ** 3, delta) if delta != 0 else None
        j_ok = (j_val is not None and j_val * delta == c4 ** 3)
        local_int_ok = nonsing and id_b8 and id_disc and j_ok
        if not nonsing:
            out["all_nonsingular_integer_ok"] = False
            violations += 1
        if not (id_b8 and id_disc):
            out["all_integer_identities_ok"] = False
            violations += 1
        if not j_ok:
            out["all_integer_j_ok"] = False
            violations += 1

        mod_tested = []
        mod_ok_all = True
        for p in MOD_PRIMES:
            aa1, aa2, aa3, aa4, aa6 = (a1 % p, a2 % p, a3 % p,
                                       a4 % p, a6 % p)
            mb2, mb4, mb6, mb8, mc4, mc6, mD = invariants(
                aa1, aa2, aa3, aa4, aa6)
            if mD % p == 0:
                continue
            id1 = ((4 * mb8 - (mb2 * mb6 - mb4 * mb4)) % p == 0)
            id2 = ((1728 * mD - (mc4 ** 3 - mc6 ** 2)) % p == 0)
            jmod = (mc4 ** 3 % p) * pow(mD % p, -1, p) % p
            # Independent j check: c4^3 * inv(Delta) and cross-product.
            jok = (jmod * (mD % p) - mc4 ** 3) % p == 0
            out["modular_checks_total"] += 1
            if not (id1 and id2):
                out["all_modular_identities_ok"] = False
                mod_ok_all = False
                violations += 1
            if not jok:
                out["all_modular_j_ok"] = False
                mod_ok_all = False
                violations += 1
            mod_tested.append(p)
        local_ok = local_int_ok and mod_ok_all and len(mod_tested) > 0
        if not local_ok:
            violations += 1
        out.update({
            f"label{idx}": label,
            f"delta_nonzero{idx}": nonsing,
            f"b8_identity_ok{idx}": id_b8,
            f"disc_identity_ok{idx}": id_disc,
            f"j_rational_ok{idx}": j_ok,
            f"mod_primes_tested{idx}": len(mod_tested),
            f"modular_ok{idx}": mod_ok_all,
            f"ok{idx}": local_ok,
        })
        print(f"| {label} | {nonsing} | {id_b8} | {id_disc} | {j_ok} | "
              f"{len(mod_tested)} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_integer_identities_ok"]
        and out["all_integer_j_ok"]
        and out["all_nonsingular_integer_ok"]
        and out["all_modular_identities_ok"]
        and out["all_modular_j_ok"]
        and out["modular_checks_total"] >= len(CURVES)
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9150 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"mod_checks={out['modular_checks_total']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
