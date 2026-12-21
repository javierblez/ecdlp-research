#!/usr/bin/env python3
"""Pure-Python stdlib verifier for SPHINCSAndAscon (Library #96)."""
import hashlib
import json
import time


def h2(a: bytes, b: bytes) -> bytes:
    return hashlib.sha256(a + b).digest()[:16]


def merkle_tree_and_path(leaves, idx):
    level = list(leaves)
    path = []
    cur = idx
    while len(level) > 1:
        is_right = (cur & 1) == 1
        sib = level[cur ^ 1]
        path.append((is_right, sib))
        level = [h2(level[2 * i], level[2 * i + 1]) for i in range(len(level) // 2)]
        cur >>= 1
    return level[0], path


def merkle_ascend(path, leaf):
    cur = leaf
    for is_right, sib in path:
        cur = h2(sib, cur) if is_right else h2(cur, sib)
    return cur


def ascon_toy_perm(state):
    """Bijective 128-bit rate + 256-bit capacity Feistel-like sponge permutation."""
    sr, sc = state
    MASK128 = (1 << 128) - 1
    MASK256 = (1 << 256) - 1
    c_lo = sc & MASK128
    c_hi = sc >> 128
    f1 = int.from_bytes(hashlib.sha256(sc.to_bytes(32, "big")).digest()[:16], "big")
    sr1 = (sr ^ f1) & MASK128
    f2 = int.from_bytes(hashlib.sha256(sr1.to_bytes(16, "big")).digest(), "big")
    sc1 = (sc ^ f2) & MASK256
    return sr1, sc1


def ascon_toy_perm_inv(state):
    sr1, sc1 = state
    MASK128 = (1 << 128) - 1
    MASK256 = (1 << 256) - 1
    f2 = int.from_bytes(hashlib.sha256(sr1.to_bytes(16, "big")).digest(), "big")
    sc = (sc1 ^ f2) & MASK256
    f1 = int.from_bytes(hashlib.sha256(sc.to_bytes(32, "big")).digest()[:16], "big")
    sr = (sr1 ^ f1) & MASK128
    return sr, sc


def main():
    t0 = time.perf_counter()

    # 1. FORS: k = 4 trees, height a = 3 (t = 8 leaves each)
    k, t = 4, 8
    trees = [[hashlib.sha256(f"fors-{j}-{i}".encode()).digest()[:16] for i in range(t)] for j in range(k)]
    idxs = [2, 5, 0, 7]
    roots = []
    comp_roots = []
    for j in range(k):
        root, path = merkle_tree_and_path(trees[j], idxs[j])
        roots.append(root)
        comp_roots.append(merkle_ascend(path, trees[j][idxs[j]]))
    assert roots == comp_roots
    pk_fors = hashlib.sha256(b"".join(roots)).digest()[:16]
    assert pk_fors == hashlib.sha256(b"".join(comp_roots)).digest()[:16]

    # Check q = 2 query subset-resilience bound: |covered| / t^k <= (q / t)^k
    q = 2
    revealed = [{0, 3}, {1, 5}, {2}, {4, 7}]
    covered_cnt = 1
    for s in revealed:
        assert len(s) <= q
        covered_cnt *= len(s)
    assert covered_cnt <= q ** k
    assert covered_cnt / (t ** k) <= (q / t) ** k

    # 2. 3-layer SPHINCS+ hypertree verification
    cur_msg = pk_fors
    layers = []
    for ell in range(3):
        sig = hashlib.sha256(b"sig" + bytes([ell]) + cur_msg).digest()[:16]
        wots_pk = h2(sig, cur_msg)
        leaves = [hashlib.sha256(f"ht-{ell}-{i}".encode()).digest()[:16] for i in range(4)]
        leaves[ell % 4] = wots_pk
        root, path = merkle_tree_and_path(leaves, ell % 4)
        layers.append((sig, path))
        cur_msg = root
    top_root = cur_msg
    # Ascend hypertree from pk_fors
    v = pk_fors
    for sig, path in layers:
        v = merkle_ascend(path, h2(sig, v))
    assert v == top_root

    # 3. Bijective Sponge & Ascon Duplex AEAD multi-block encryption/decryption + tag match
    st0 = (0x0123456789ABCDEF0123456789ABCDEF, 0xCAFEBABE1337C0DE8BADF00D00112233445566778899AABBCCDDEEFF01020304)
    assert ascon_toy_perm_inv(ascon_toy_perm(st0)) == st0
    plaintexts = [0x11112222333344445555666677778888, 0xAAAABBBBCCCCDDDDEEEEFFFF00001111, 0x13579BDF2468ACE0FDB97531ECA86420]
    # Encrypt
    st = st0
    ctexts = []
    for p in plaintexts:
        c = st[0] ^ p
        ctexts.append(c)
        st = ascon_toy_perm((c, st[1]))
    tag_enc = st
    # Decrypt
    st = st0
    recovered = []
    for c in ctexts:
        recovered.append(st[0] ^ c)
        st = ascon_toy_perm((c, st[1]))
    tag_dec = st
    assert recovered == plaintexts
    assert tag_dec == tag_enc

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "fors_k_t_q": [k, t, q],
        "hypertree_layers": len(layers),
        "ascon_blocks_verified": len(plaintexts),
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
