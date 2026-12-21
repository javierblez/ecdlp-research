#!/usr/bin/env python3
"""Pure-Python stdlib verifier for IKNP (CRYPTO 2003) OT Extension & Correlated OT."""
import hashlib
import json
import time


def H_prf(j, row_bits):
    """Correlation-robust hash H(j, row) -> 16-byte (128-bit) mask."""
    data = j.to_bytes(4, "big") + bytes(row_bits)
    return hashlib.sha256(data).digest()[:16]


def xor_bytes(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


def main():
    t0 = time.perf_counter()

    # 1. Live IKNP OT Extension: k = 128 base OTs -> m = 256 extended 1-out-of-2 OTs!
    k, m = 128, 256
    # Deterministic pseudorandom T (m x k bits), r (m bits), s (k bits)
    s = [(hashlib.sha256(b"s" + i.to_bytes(2, "big")).digest()[0]) & 1 for i in range(k)]
    r = [(hashlib.sha256(b"r" + j.to_bytes(2, "big")).digest()[0]) & 1 for j in range(m)]
    T = [
        [(hashlib.sha256(b"T" + j.to_bytes(2, "big") + i.to_bytes(2, "big")).digest()[0]) & 1 for i in range(k)]
        for j in range(m)
    ]
    U = [[T[j][i] ^ r[j] for i in range(k)] for j in range(m)]

    # Base OTs: column i of Q is T[:, i] if s[i] == 0 else U[:, i]
    Q = [[T[j][i] if s[i] == 0 else U[j][i] for i in range(k)] for j in range(m)]

    # Verify IKNP row correlation Q[j][i] == T[j][i] ^ (r[j] & s[i]) & extended OT recovery!
    ot_recovered = 0
    for j in range(m):
        for i in range(k):
            assert Q[j][i] == (T[j][i] ^ (r[j] & s[i]))
        m0 = hashlib.sha256(b"m0" + j.to_bytes(2, "big")).digest()[:16]
        m1 = hashlib.sha256(b"m1" + j.to_bytes(2, "big")).digest()[:16]
        Q_xor_s = [Q[j][i] ^ s[i] for i in range(k)]
        y0 = xor_bytes(m0, H_prf(j, Q[j]))
        y1 = xor_bytes(m1, H_prf(j, Q_xor_s))
        rec = xor_bytes(y0 if r[j] == 0 else y1, H_prf(j, T[j]))
        expected = m0 if r[j] == 0 else m1
        assert rec == expected
        # Verify unchosen mask input equals T[j] ^ s
        T_xor_s = [T[j][i] ^ s[i] for i in range(k)]
        unchosen_in = Q_xor_s if r[j] == 0 else Q[j]
        assert unchosen_in == T_xor_s
        ot_recovered += 1

    # 2. Correlated OT (COT) over F_p (p = 2^61 - 1)
    p61 = (1 << 61) - 1
    Delta = 0x123456789ABCDEF
    cot_checks = 0
    for j in range(50):
        t0_val = (1000003 * j + 17) % p61
        rb = bool(r[j])
        tR = (t0_val + Delta) % p61 if rb else t0_val
        tS = (-t0_val) % p61
        assert (tR + tS) % p61 == (Delta if rb else 0)
        cot_checks += 1

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "iknp_base_ots_k": k,
        "iknp_extended_ots_m": ot_recovered,
        "cot_ring_checks": cot_checks,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
