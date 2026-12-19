import glob,zlib,base64
R={int(l.split()[0]):int(l.split()[3]) for l in open('curves.txt') if l.strip()}
out=['@curves']+[l.strip() for l in open('curves.txt') if l.strip()]
out.append('@rows'); n=0; seen=set()
for f in sorted(glob.glob('res/r_*.txt')):
    pl=None
    for l in open(f):
        l=l.strip()
        if not l: continue
        t=l.split()
        if t[0]=='#':
            pl=[int(x) for x in t[4:]]
            if (t[2],t[3]) not in seen: seen.add((t[2],t[3])); out.append(l)
            continue
        n+=1
        if int(t[11])==0:
            cidx=int(t[0]); r=R[cidx]; m=int(t[3])
            d=[(int(t[16+q])-pl[q])%r for q in range(m)]
            t=t[:16]+([str(x) for x in d] if any(d) else [])
        out.append(' '.join(t))
open('data.b64','w').write(base64.b64encode(zlib.compress('\n'.join(out).encode(),9)).decode()); print(n)
