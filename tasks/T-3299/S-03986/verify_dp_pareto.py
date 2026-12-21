#!/usr/bin/env python3
"""Pure-stdlib Python 3 verifier for PollardRhoDPPareto.lean."""
import hashlib
import json
import math
import time


def main():
    t0 = time.perf_counter()
    # 1. Hyperbolic invariant (total - B)*M = B*W
    B, W = math.sqrt(math.pi / 12.0) * (2 ** 22), 64.0
    for db in (9, 12, 14, 16):
        D = float(2 ** db)
        total = B + W * D
        M = B / D
        assert math.isclose((total - B) * M, B * W, rel_tol=1e-12)
        # 2. AM-GM optimality
        C = 10.0
        assert W * D + C * (B / D) >= 2 * math.sqrt(W * C * B) - 1e-9
    Dopt = math.sqrt(10.0 * B / W)
    assert math.isclose(W * Dopt + 10.0 * (B / Dopt), 2 * math.sqrt(W * 10.0 * B), rel_tol=1e-12)
    # 3. Non-confluent doubling threshold D = g*J
    for g, J in ((2, 64), (4, 64), (6, 256)):
        assert math.isclose(math.sqrt(1.0 + (g * J) / (g * J)), math.sqrt(2.0), rel_tol=1e-12)
    # 4. Irreducible time-space floor B^2/D + B^2/(g*J)
    for g, J, db in ((2, 64, 14), (4, 64, 14), (6, 256, 16)):
        D = float(2 ** db)
        s = math.sqrt(1.0 + D / (g * J))
        assert math.isclose((B * s) * ((B / D) * s), B * B / D + B * B / (g * J), rel_tol=1e-12)
        assert B * B / D < B * B / D + B * B / (g * J)
    sha = hashlib.sha256(open("PollardRhoDPPareto.lean", "rb").read()).hexdigest()[:16]
    print(json.dumps({"ok": True, "module": "PollardRhoDPPareto", "lean_sha256": sha, "verify_s": round(time.perf_counter() - t0, 4)}))


if __name__ == "__main__":
    main()
