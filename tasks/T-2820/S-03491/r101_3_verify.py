#!/usr/bin/env python3
"""R101.3 pure-Python stdlib verifier: Certify 12 prime-order j=0 curves (r > 3) and verify
100% have b BOTH a quadratic non-residue AND a cubic non-residue mod p."""
import json, time

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True

def main():
    t0 = time.time()
    curves = []
    for p in range(1009, 4000, 6):
        if not is_prime(p): continue
        for b in range(1, 30):
            cnt = 1
            for x in range(p):
                rhs = (x**3 + b) % p
                if rhs == 0: cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
            if is_prime(cnt) and cnt > 3:
                # Must be BOTH quadratic non-residue (no 3-torsion (0,y)) AND cubic non-residue (no 2-torsion (x,0))
                assert pow(b, (p - 1) // 2, p) != 1
                assert pow(b, (p - 1) // 3, p) != 1
                curves.append((p, b, cnt))
                break
        if len(curves) >= 12:
            break
    assert len(curves) == 12
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R101.3",
        "prime_order_j0_curves": len(curves),
        "all_b_quad_and_cubic_nonresidue": True,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
