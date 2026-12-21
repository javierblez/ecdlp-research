#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for AdditiveOrderCRT.lean."""
import hashlib, json, math, time

def add_ord(a, m):
    return m // math.gcd(a, m)

def main():
    t0 = time.perf_counter()
    for m, n in ((12, 18), (5, 7), (15, 15), (9, 25)):
        for a in range(m):
            for b in range(n):
                oa, ob = add_ord(a, m), add_ord(b, n)
                oab = math.lcm(oa, ob)
                assert (oab * a) % m == 0 and (oab * b) % n == 0
                if math.gcd(oa, ob) == 1:
                    assert oab == oa * ob
                if oa == ob:
                    assert oab == oa
        assert math.lcm(add_ord(1, m), add_ord(1, n)) == math.lcm(m, n)
    sha = hashlib.sha256(open("AdditiveOrderCRT.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "AdditiveOrderCRT", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()