import glob,zlib,base64,re
plan=[l.split() for l in open('plan.txt') if l.strip()]
out=[]
for bits in (36,40,44):
    out.append('@inst %d'%bits); out+=[l.strip() for l in open('instances%d.txt'%bits) if l.strip()]
n=0
for f in sorted(glob.glob('out/b*_k*_w*_*.txt')):
    m=re.search(r'b(\d+)_k(\d+)_w(\d+)_',f); bits,k,w=m.groups()
    psi=[p for p in plan if p[0]==bits and p[1]==k][0][2]
    out.append('@rows %s %s %s %s'%(bits,k,psi,w))
    for l in open(f):
        if l.strip():
            t=l.split(); t[11]='0'; out.append(' '.join(t[:13])); n+=1
open('data.b64','w').write(base64.b64encode(zlib.compress('\n'.join(out).encode(),9)).decode()); print(n)
