#!/usr/bin/env python3
# Pack T-2104 rows.bin (36,000 x 8 bytes row-major: flags u8, adds u24 LE, krec u32 LE;
# order ui(3) x J[1,32,128,512,1024,2048](6) x curve(20) x seed(100)) into compact columnar
# base85(lzma) format rows_t2104.bin.lzma.b85:
#  b'T2104C2\n' + bases[60] u32 LE (sum of 100 baseline J=1 adds per (ui,curve))
#  + flags[30000] + add_lo[30000] + add_mid[30000] + add_hi[30000] + krec_u32_le[120000]
# where the 30,000 row section covers J in {32,128,512,1024,2048} in order
# (ui, J_index, curve, seed). Baseline J=1 scalar checks are covered by S-02677; its per-curve
# sums are kept for C(1,s).
import base64, hashlib, lzma
US = 3; NC = 20; NS = 100; NJ = 6
raw = open('rows.bin', 'rb').read()
assert len(raw) == US * NJ * NC * NS * 8

def ridx(ui, ji, ci, si):
    return (((ui * NJ + ji) * NC + ci) * NS + si) * 8

# baseline sums (J=1 is ji=0)
bases = bytearray()
for ui in range(US):
    for ci in range(NC):
        tot = 0
        for si in range(NS):
            i = ridx(ui, 0, ci, si)
            tot += raw[i + 1] | (raw[i + 2] << 8) | (raw[i + 3] << 16)
        bases += tot.to_bytes(4, 'little')
N = US * 5 * NC * NS
flags = bytearray(N); lo = bytearray(N); mid = bytearray(N); hi = bytearray(N); kr = bytearray(4 * N)
k = 0
for ui in range(US):
    for ji in range(1, 6):
        for ci in range(NC):
            for si in range(NS):
                i = ridx(ui, ji, ci, si)
                flags[k] = raw[i]; lo[k] = raw[i + 1]; mid[k] = raw[i + 2]; hi[k] = raw[i + 3]
                kr[4 * k:4 * k + 4] = raw[i + 4:i + 8]
                k += 1
assert k == N == 30000
packed = b'T2104C2\n' + bytes(bases) + bytes(flags) + bytes(lo) + bytes(mid) + bytes(hi) + bytes(kr)
assert len(packed) == 8 + 240 + 4 * 30000 + 120000
z = lzma.compress(packed, preset=9)
b85 = base64.b85encode(z)
open('rows_t2104.bin.lzma.b85', 'wb').write(b85)
open('packed_test.bin', 'wb').write(packed)
print('packed_raw', len(packed), 'lzma', len(z), 'b85', len(b85),
      'sha256_packed', hashlib.sha256(packed).hexdigest(), 'sha256_b85', hashlib.sha256(b85).hexdigest())
