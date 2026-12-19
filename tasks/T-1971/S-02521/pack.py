import glob,zlib,base64,struct
out=bytearray(); n=0
rows={}
for f in sorted(glob.glob('out/c44_*.txt')):
    for l in open(f):
        if l.strip():
            t=l.split(); rows[int(t[0])]=(int(t[6]),int(t[12]))
for i in range(15000):
    ad,fo=rows[i]; out+=struct.pack('<I',ad)[:4]+struct.pack('<Q',fo)[:6]
open('data.b64','w').write(base64.b64encode(zlib.compress(bytes(out),9)).decode()); print(len(rows))
