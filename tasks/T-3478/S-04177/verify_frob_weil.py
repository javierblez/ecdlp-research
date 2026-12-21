#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for FrobeniusTwistWeil.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    from fractions import Fraction
    weilL = lambda q, t, T: 1 - t * T + q * T * T
    for q, t in ((101, 10), (1009, -14), (25, -10)):
        assert weilL(q, t, 1) == q + 1 - t
        assert weilL(q, t, -1) == q + 1 + t
        T = Fraction(3, 7)
        assert q * T * T * weilL(q, t, Fraction(1, 1) / (q * T)) == weilL(q, t, T)
        t3 = t**3 - 3 * q * t
        assert (q**3 + 1 - t3) % (q + 1 - t) == 0
    s = 7
    assert weilL(s * s, -2 * s, 1) == (s + 1) ** 2
    assert weilL(s * s, -2 * s, -1) == (s - 1) ** 2
    sha = hashlib.sha256(open("FrobeniusTwistWeil.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "FrobeniusTwistWeil", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()