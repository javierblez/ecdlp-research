#!/usr/bin/env python3
# Pack T-2089 rows.bin (19,200 x 25 bytes: flags u8 + adds, rounds, entries, useless, capped, krec u32 LE)
# into columnar base85(lzma) rows_t2089.bin.lzma.b85:
#  magic b'T2089C1\n' + flags[19200] + rounds_u32_le[19200] + tail[19200] + entries_u16_le[19200]
#  + capped_u8[19200] + krec_u32_le[19200]
# where tail = w*rounds - adds (in [0,w-1]; adds counted per walker step, final lockstep round may be
# partial when a walker solves), useless=0 in all rows (checked, not shipped).
import base64, hashlib, lzma, struct

raw = open('rows.bin', 'rb').read()
N = 19200
assert len(raw) == N * 25, len(raw)
WL = [1, 4, 16, 64]
flags = bytearray(N); rounds = bytearray(4 * N); tail = bytearray(N); entries = bytearray(2 * N)
capped = bytearray(N); krec = bytearray(4 * N)
n = 0; bad_us = 0; max_ent = 0; max_cap = 0
for ji in range(2):
    for ci in range(4):
        for di in range(3):
            for wi in range(4):
                for cu in range(5):
                    for si in range(40):
                        fl, adds, rnd, ent, us, cap, kr = struct.unpack_from('<B5I', raw, n * 25 + 0) if False else struct.unpack_from('<B6I', raw, n * 25)
                        w = WL[wi]
                        t = rnd * w - adds
                        assert 0 <= t < w, (n, w, rnd, adds, t)
                        assert ent < 65536 and cap < 256
                        if us != 0: bad_us += 1
                        flags[n] = fl; struct.pack_into('<I', rounds, 4 * n, rnd); tail[n] = t
                        struct.pack_into('<H', entries, 2 * n, ent); capped[n] = cap
                        struct.pack_into('<I', krec, 4 * n, kr)
                        max_ent = max(max_ent, ent); max_cap = max(max_cap, cap)
                        n += 1
assert n == N and bad_us == 0
packed = b'T2089C1\n' + bytes(flags) + bytes(rounds) + bytes(tail) + bytes(entries) + bytes(capped) + bytes(krec)
assert len(packed) == 8 + N * (1 + 4 + 1 + 2 + 1 + 4)
z = lzma.compress(packed, preset=9)
b85 = base64.b85encode(z)
open('rows_t2089.bin.lzma.b85', 'wb').write(b85)
print('packed_raw', len(packed), 'lzma', len(z), 'b85', len(b85), 'max_entries', max_ent, 'max_capped', max_cap)
print('sha256_packed', hashlib.sha256(packed).hexdigest())
print('sha256_b85', hashlib.sha256(b85).hexdigest())
