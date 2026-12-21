#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for P6SubchannelCeiling.lean."""
import hashlib
import json
import time
from fractions import Fraction


def main():
    t0 = time.perf_counter()
    T = Fraction(16_000_000)
    for tau_i in (0, 115_000, 300_000, 515_000, 699_999):
        tau = Fraction(tau_i)
        r22 = 2 * ((T - tau) / 6)
        r12 = (T - tau) / 6
        assert r22 == (T - tau) / 3 <= T / 3
        assert r12 <= T / 6
        assert r22 == 2 * r12
        assert r22 > Fraction(5_100_000)
        assert r12 < r22
    assert (T - 700_000) / 3 == Fraction(5_100_000)
    assert (T - 700_001) / 3 < Fraction(5_100_000)
    # T-3038 adaptive threshold at P=6, T=8M
    for tau_i in (0, 400_000, 799_999):
        assert (Fraction(8_000_000) - tau_i) / 6 > Fraction(9, 10) * Fraction(8_000_000, 6)
    # T-3037 Arm 0 P=4
    for tau_i in (0, 200_000, 399_999):
        assert (T - tau_i) / 4 > Fraction(3_900_000)
    sha = hashlib.sha256(open("P6SubchannelCeiling.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "P6SubchannelCeiling", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))


if __name__ == "__main__":
    main()
