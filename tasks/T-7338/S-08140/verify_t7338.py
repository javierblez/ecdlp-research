#!/usr/bin/env python3
# T-7338 launcher: decodes the stdlib-zlib bundle (verify_impl.py, census_t7338.py, compact rows_t7338.json) and runs the verifier.
import base64,zlib,json,os,subprocess,sys
D=os.path.dirname(os.path.abspath(__file__))
B=json.loads(zlib.decompress(base64.b64decode(open(os.path.join(D,"bundle.b64"),"rb").read())).decode())
for k in ("verify_impl.py","census_t7338.py","rows_t7338.json"):
    open(os.path.join(D,k),"w",encoding="utf-8",newline="\n").write(B[k])
raise SystemExit(subprocess.call([sys.executable,os.path.join(D,"verify_impl.py")]))
