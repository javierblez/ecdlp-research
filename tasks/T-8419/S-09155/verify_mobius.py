#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed Möbius transformation
composition, determinant-scaling, and inverse formalization over small prime
fields."""
import hashlib
import json

PRIMES = (101, 1009, 10007, 1000003)


def det(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod


def mob(a, b, c, d, x, p):
    den = (c * x + d) % p
    num = (a * x + b) % p
    if den == 0:
        return None
    return (num * pow(den, -1, p)) % p


def main():
    violations = 0
    cases = 0
    comp_ok = 0
    scale_ok = 0
    inverse_ok = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            a = det(f"mob:{pidx}:{idx}:a", p)
            b = det(f"mob:{pidx}:{idx}:b", p)
            c = det(f"mob:{pidx}:{idx}:c", p)
            d = det(f"mob:{pidx}:{idx}:d", p)
            e = det(f"mob:{pidx}:{idx}:e", p)
            f = det(f"mob:{pidx}:{idx}:f", p)
            g = det(f"mob:{pidx}:{idx}:g", p)
            h = det(f"mob:{pidx}:{idx}:h", p)
            x = det(f"mob:{pidx}:{idx}:x", p)
            s = 1 + det(f"mob:{pidx}:{idx}:s", p - 1)
            # Ensure denominators nonzero by adjusting x if needed.
            if (g * x + h) % p == 0 or (c * x + d) % p == 0:
                x = (x + 1) % p
            if ((c * e + d * g) * x + (c * f + d * h)) % p == 0:
                x = (x + 1) % p
            if ((g * x + h) % p == 0 or (c * x + d) % p == 0 or
                    ((c * e + d * g) * x + (c * f + d * h)) % p == 0):
                violations += 1
                continue
            cases += 1
            t = mob(e, f, g, h, x, p)
            lhs = mob(a, b, c, d, t, p)
            rhs = mob((a * e + b * g) % p, (a * f + b * h) % p,
                      (c * e + d * g) % p, (c * f + d * h) % p, x, p)
            if lhs == rhs:
                comp_ok += 1
            else:
                violations += 1
            if mob((s * a) % p, (s * b) % p, (s * c) % p, (s * d) % p, x, p) == \
                    mob(a, b, c, d, x, p):
                scale_ok += 1
            else:
                violations += 1
            detm = (a * d - b * c) % p
            if detm != 0:
                invlhs = mob(d, (-b) % p, (-c) % p, a, mob(a, b, c, d, x, p), p)
                if invlhs == x:
                    inverse_ok += 1
                else:
                    violations += 1
            else:
                inverse_ok += 1  # vacuous determinant-zero cases excluded later
                # Count separately in report; recompute nondegenerate count below.
        # redo inverse count properly over nondegenerate inputs
    # Recompute inverse count over nondegenerate cases only.
    inverse_ok = 0
    degenerate = 0
    for pidx, p in enumerate(PRIMES):
        for idx in range(20):
            a = det(f"mob:{pidx}:{idx}:a", p)
            b = det(f"mob:{pidx}:{idx}:b", p)
            c = det(f"mob:{pidx}:{idx}:c", p)
            d = det(f"mob:{pidx}:{idx}:d", p)
            x = det(f"mob:{pidx}:{idx}:x", p)
            if (c * x + d) % p == 0:
                x = (x + 1) % p
            if (c * x + d) % p == 0:
                continue
            if (a * d - b * c) % p == 0:
                degenerate += 1
                continue
            t = mob(a, b, c, d, x, p)
            invlhs = mob(d, (-b) % p, (-c) % p, a, t, p)
            if invlhs == x:
                inverse_ok += 1
            else:
                violations += 1
    out = {
        "proposal": "mobius_transform",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": cases,
        "composition_ok": comp_ok,
        "scaling_invariance_ok": scale_ok,
        "nondegenerate_cases": cases - degenerate,
        "inverse_ok": inverse_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and comp_ok == cases
            and scale_ok == cases
            and inverse_ok == cases - degenerate
        ),
    }
    print("Möbius transformation proposal preflight verifier.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
