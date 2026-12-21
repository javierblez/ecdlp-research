#!/usr/bin/env python3
"""R92.2 pure-Python stdlib verifier: Homogeneous & Jacobian projective scaling invariance on j=0 curves."""
import json, random

def main():
    rng = random.Random(9202)
    p = 1009; b = 7
    checks = 0
    for x in range(1, p):
        rhs = (x**3 + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(yy for yy in range(p) if (yy*yy)%p == rhs)
            t = rng.randrange(1, p)
            # Homogeneous (t*x, t*y, t)
            assert ((t*y)**2 * t) % p == ((t*x)**3 + b * t**3) % p
            # Jacobian (t^2*x, t^3*y, t)
            assert ((t**3 * y)**2) % p == ((t**2 * x)**3 + b * t**6) % p
            checks += 1
            if checks >= 100: break
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R92.2", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
