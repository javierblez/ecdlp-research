#!/usr/bin/env python3
# Pack rows.bin (24000 x 8 bytes row-major: flags u8, adds u24 LE, krec u32 LE) into the
# columnar format b'T2098C1\n' + flags[24000] + adds_u24[24000] + krec_u32[24000]
# compressed with lzma and base64-encoded as rows_t2098.bin.lzma.b64.
import base64, hashlib, lzma, sys
src = sys.argv[1] if len(sys.argv) > 1 else 'rows.bin'
dst = sys.argv[2] if len(sys.argv) > 2 else 'rows_t2098.bin.lzma.b64'
raw = open(src, 'rb').read()
N = 24000
assert len(raw) == N * 8, len(raw)
flags = bytearray(N); adds = bytearray(3 * N); krecs = bytearray(4 * N)
for i in range(N):
    flags[i] = raw[i * 8]
    adds[i * 3:i * 3 + 3] = raw[i * 8 + 1:i * 8 + 4]
    krecs[i * 4:i * 4 + 4] = raw[i * 8 + 4:i * 8 + 8]
packed = b'T2098C1\n' + bytes(flags) + bytes(adds) + bytes(krecs)
blob = lzma.compress(packed, preset=9)
b64 = base64.b64encode(blob)
open(dst, 'wb').write(b64)
print('packed_raw', len(packed), 'lzma', len(blob), 'b64', len(b64), 'sha256_packed', hashlib.sha256(packed).hexdigest(), 'sha256_b64', hashlib.sha256(b64).hexdigest())
