import glob,zlib,base64,re
out=['@inst 40']+[l.strip() for l in open('instances40.txt') if l.strip()]
n=0
for f in sorted(glob.glob('out/w*_d*_*.txt')):
    w=re.search(r'w(\d+)_',f).group(1)
    out.append('@rows '+w)
    for l in open(f):
        if l.strip():
            t=l.split(); t[11]='0'; t=t[:13]   # drop lag histograms and seconds
            out.append(' '.join(t)); n+=1
open('data.b64','w').write(base64.b64encode(zlib.compress('\n'.join(out).encode(),9)).decode()); print(n)
