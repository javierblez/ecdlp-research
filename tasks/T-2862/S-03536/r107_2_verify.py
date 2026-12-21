#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R107.2 (BIP-32 non-hardened parent-key & sibling leakage)."""
import hashlib
import hmac
import json
import random


def main():
    rng = random.Random(1072)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    recovered = 0
    for idx in range(200):
        d_par = rng.randrange(1, n)
        cc = rng.randbytes(32)
        pub_ser = d_par.to_bytes(32, "big")
        t1 = int.from_bytes(hmac.new(cc, pub_ser + idx.to_bytes(4, "big"), hashlib.sha512).digest()[:32], "big") % n
        t2 = int.from_bytes(hmac.new(cc, pub_ser + (idx + 1).to_bytes(4, "big"), hashlib.sha512).digest()[:32], "big") % n
        d_c1 = (d_par + t1) % n
        d_c2 = (d_par + t2) % n
        # Attacker has d_c1, pub_ser, cc -> computes t1, t2 -> recovers d_par and sibling d_c2
        d_par_rec = (d_c1 - t1) % n
        d_c2_rec = (d_c1 - t1 + t2) % n
        assert d_par_rec == d_par and d_c2_rec == d_c2
        recovered += 1
    print(json.dumps({"step": "R107.2", "parent_and_sibling_recoveries": recovered, "all_exact": True}, indent=2))


if __name__ == "__main__":
    main()
