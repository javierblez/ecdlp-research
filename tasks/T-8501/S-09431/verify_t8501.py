#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8501 (ECDLP.R408J0.H2):
eta_3(P) == [2]phi(P) + P on j=0 curves y^2=x^3+b over F_p for
p in {1009,2029,4099} and b in {1,4,7}, for all affine points with x != 0.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import time

PRIMES = (1009, 2029, 4099)
B_VALUES = (1, 4, 7)


def sqrt_table(p):
    tab = {}
    for y in range(p):
        tab.setdefault((y * y) % p, y)
    return tab


def make_ops(p):
    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
        else:
            lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    return add


def main():
    t0 = time.perf_counter()
    violations = 0
    out = {
        "task": "T-8501",
        "theorem": "ECDLP.R408J0.H2",
        "no_security_claim": True,
    }
    total_points = 0
    total_curve_ok = 0
    total_eta_matches = 0
    for p in PRIMES:
        beta = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        s = (2 * beta + 1) % p
        s2 = s * s % p
        s3 = s2 * s % p
        if not (pow(beta, 3, p) == 1 and beta != 1
                and s != 0 and s2 == (-3) % p):
            violations += 1
        add = make_ops(p)
        sq = sqrt_table(p)
        prime_points = 0
        prime_curve_ok = 0
        prime_matches = 0
        for b in B_VALUES:
            pts = []
            for x in range(p):
                rhs = (pow(x, 3, p) + b) % p
                if rhs in sq:
                    y0 = sq[rhs]
                    pts.append((x, y0))
                    if y0 != 0:
                        pts.append((x, p - y0))
            for P in pts:
                x, y = P
                if x == 0:
                    continue
                prime_points += 1
                total_points += 1
                x3 = pow(x, 3, p)
                x2 = (x * x) % p
                num_x = (x3 + 4 * b) % p
                den_x = (s2 * x2) % p
                num_y = (y * ((x3 - 8 * b) % p)) % p
                den_y = (s3 * x3) % p
                if den_x == 0 or den_y == 0:
                    violations += 1
                    continue
                xp = num_x * pow(den_x, -1, p) % p
                yp = num_y * pow(den_y, -1, p) % p
                # eta_3 curve preservation y'^2 == x'^3 + b
                if (yp * yp - (pow(xp, 3, p) + b)) % p == 0:
                    prime_curve_ok += 1
                    total_curve_ok += 1
                else:
                    violations += 1
                # phi(x,y) = (beta*x, y), compare eta_3(P) to [2]phi(P)+P
                phiP = ((beta * x) % p, y)
                phi2P = add(phiP, phiP)
                rhs_pt = add(phi2P, P)
                if rhs_pt == (xp, yp):
                    prime_matches += 1
                    total_eta_matches += 1
                else:
                    violations += 1
        prefix = f"p{p}"
        out[f"{prefix}_beta"] = beta
        out[f"{prefix}_s"] = s
        out[f"{prefix}_points_x_nonzero"] = prime_points
        out[f"{prefix}_eta_curve_ok"] = prime_curve_ok
        out[f"{prefix}_eta_eq_2phi_plus_P_ok"] = prime_matches
        if not (prime_points == prime_curve_ok == prime_matches
                and prime_points > 0):
            violations += 1

    out["total_points_x_nonzero"] = total_points
    out["total_eta_curve_ok"] = total_curve_ok
    out["total_eta_eq_2phi_plus_P_ok"] = total_eta_matches
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_points == 21513
        and total_curve_ok == total_points
        and total_eta_matches == total_points
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8501 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
