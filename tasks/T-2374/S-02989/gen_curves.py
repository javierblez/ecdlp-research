import math, random, json
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == p: return True
        if n % p == 0: return False
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x == 1 or x == n-1: continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def add(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        lam=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else:
        lam=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(lam*lam-x1-x2)%p; y3=(lam*(x1-x3)-y1)%p
    return (x3,y3)
def mul(k,P,a,p):
    R=None; B=P
    while k:
        if k&1: R=add(R,B,a,p)
        k>>=1
        if k: B=add(B,B,a,p)
    return R
def count_pts(P,a,p):
    Q0=mul(p+1,P,a,p)
    m=int(math.isqrt(4*math.isqrt(p)+1))+2
    baby={}; B=None
    for j in range(m):
        if B is not None: baby[B]=j
        B=add(B,P,a,p)
    mP=mul(m,P,a,p); negmP=(mP[0],(-mP[1])%p)
    R=Q0; lim=2*math.isqrt(p)+m
    for i in range(lim//m+2):
        if R in baby:
            t=i*m+baby[R]; return p+1-t
        R=add(R,negmP,a,p)
    return None
def gen(bits, seed):
    rng=random.Random(seed)
    lo=1<<(bits-1); hi=1<<bits
    while True:
        p=rng.randrange(lo,hi)
        if not is_prime(p): continue
        a=rng.randrange(1,p); b=rng.randrange(1,p)
        if (4*pow(a,3,p)+27*pow(b,2,p))%p==0: continue
        while True:
            x=rng.randrange(p); rhs=(x*x*x+a*x+b)%p
            if pow(rhs,(p-1)//2,p)==1:
                # Tonelli-Shanks
                q=p-1; s=0
                while q%2==0: q//=2; s+=1
                z=2
                while pow(z,(p-1)//2,p)!=p-1: z+=1
                m=s; c=pow(z,q,p); t=pow(rhs,q,p); r=pow(rhs,(q+1)//2,p)
                while t!=1:
                    i=1; tt=t*t%p
                    while tt!=1: tt=tt*tt%p; i+=1
                    bb=pow(c,1<<(m-i-1),p); m=i; c=bb*bb%p; t=t*c%p; r=r*bb%p
                y=r
                if (y*y-rhs)%p==0: break
        N=count_pts((x,y),a,p)
        if N and is_prime(N):
            return {"bits":bits,"p":p,"a":a,"b":b,"P":[x,y],"n":N}
if __name__=="__main__":
    out=[]
    for bits,seed in [(16,23741),(17,23742),(18,23743),(19,23744)]:
        c=gen(bits,seed); out.append(c); print(c["bits"],c["p"],c["n"])
    json.dump(out,open("curves_t2374.json","w"),indent=1)
