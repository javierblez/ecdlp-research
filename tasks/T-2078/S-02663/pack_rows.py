#!/usr/bin/env python3
# Pack rows.bin (9600 x 25 bytes: flags u8 + adds, rounds, entries, useless, capped, krec u32 LE)
# into rows_t2078.bin.lzma.b64 and report size/hashes.
import base64, hashlib, lzma, sys
src = sys.argv[1] if len(sys.argv) > 1 else 'rows.bin'
dst = sys.argv[2] if len(sys.argv) > 2 else 'rows_t2078.bin.lzma.b64'
raw = open(src, 'rb').read()
assert len(raw) == 9600 * 25, len(raw)
blob = lzma.compress(raw, preset=9)
b64 = base64.b64encode(blob)
open(dst, 'wb').write(b64)
print('raw', len(raw), 'lzma', len(blob), 'b64', len(b64), 'sha256_raw', hashlib.sha256(raw).hexdigest(), 'sha256_b64', hashlib.sha256(b64).hexdigest())
