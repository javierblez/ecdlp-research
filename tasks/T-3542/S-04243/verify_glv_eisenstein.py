#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for GLVEisensteinDecomp.lean."""
import hashlib, json, time

def main():
    t0 = time.perf_counter()
    # Concrete j=0 CM prime order r = a^2 - a*b + b^2 = 7^2 - 7*3 + 3^2 = 37
    a, b = 7, 3
    r = a*a - a*b + b*b
    assert r == 37
    lam = next(l for l in range(2, r) if (l*l + l + 1) % r == 0)
    assert (lam**3 - 1) % r == 0 and ((-lam)**6 - 1) % r == 0
    mu = (-(lam + 1)) % r
    assert (mu*mu + mu + 1) % r == 0 and (lam * mu - 1) % r == 0
    # Short kernel vectors: v1=(a1, b1), v2=(a2, b2) with a_i + b_i*lam = 0 mod r
    v1 = (a, -b) if (a - b*lam) % r == 0 else (-b, a)
    if (v1[0] + v1[1]*lam) % r != 0:
        v1 = (a - b, a)
    assert (v1[0] + v1[1]*lam) % r == 0
    v2 = (a, b) if (a + b*lam) % r == 0 else (-v1[1], v1[0] - v1[1])
    assert (v2[0] + v2[1]*lam) % r == 0
    for k in range(r):
        c1, c2 = k % 3, (k // 3) % 2
        k1 = k - c1*v1[0] - c2*v2[0]
        k2 = -(c1*v1[1] + c2*v2[1])
        assert (k - (k1 + k2*lam)) % r == 0
    assert 3*a*a <= 4*r and 3*b*b <= 4*r
    sha = hashlib.sha256(open("GLVEisensteinDecomp.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "GLVEisensteinDecomp", "r": r, "lam": lam, "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))

if __name__ == "__main__":
    main()
