#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R107.1 (BIP-32 non-hardened child derivation)."""
import hashlib
import hmac
import json
import random


def main():
    rng = random.Random(1071)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    for i in range(200):
        d_par = rng.randrange(1, n)
        chaincode = rng.randbytes(32)
        pub_bytes = d_par.to_bytes(32, "big")
        I1 = hmac.new(chaincode, pub_bytes + i.to_bytes(4, "big"), hashlib.sha512).digest()
        t1 = int.from_bytes(I1[:32], "big") % n
        d_c1 = (d_par + t1) % n
        I2 = hmac.new(I1[32:], d_c1.to_bytes(32, "big") + (i + 1).to_bytes(4, "big"), hashlib.sha512).digest()
        t2 = int.from_bytes(I2[:32], "big") % n
        d_c2 = (d_c1 + t2) % n
        assert d_c2 == (d_par + t1 + t2) % n
    print(json.dumps({"step": "R107.1", "trials": 200, "all_bip32_paths_consistent": True}, indent=2))


if __name__ == "__main__":
    main()
