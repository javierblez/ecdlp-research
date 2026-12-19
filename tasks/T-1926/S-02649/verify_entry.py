import base64,zlib
exec(compile(zlib.decompress(base64.b64decode(open('verify.py.zlib.b64').read())),'verify.py','exec'))
