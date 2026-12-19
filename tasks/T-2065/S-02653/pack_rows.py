#!/usr/bin/env python3
# Pack rows.bin (6300 x 40 bytes: 3 arms x 10 curves x 15 sessions x 7 m x 2 escapes) into
# rows_t2065.bin.lzma.b64 and report hashes/sizes.
import base64, hashlib, lzma, sys

src = sys.argv[1] if len(sys.argv) > 1 else 'rows.bin'
dst = sys.argv[2] if len(sys.argv) > 2 else 'rows_t2065.bin.lzma.b64'
raw = open(src, 'rb').read()
assert len(raw) == 6300 * 40, len(raw)
blob = lzma.compress(raw, preset=9)
b64 = base64.b64encode(blob)
open(dst, 'wb').write(b64)
print('raw', len(raw), 'lzma', len(blob), 'b64', len(b64), 'sha256_raw', hashlib.sha256(raw).hexdigest(), 'sha256_b64', hashlib.sha256(b64).hexdigest())
