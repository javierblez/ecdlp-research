# Prototype: copy of exact integer de Weger LLL + deep insertion variants
import random, time, math
from fractions import Fraction

# ---- copied from reference T-9512 (mathematical code), pure stdlib ----
def round_div(num, den):
    if den < 0: num, den = -num, -den
    if num >= 0: return (num + (den >> 1)) // den
    return -((-num + (den >> 1)) // den)

def sub_scaled(Bk, Bl, q):
    if q == 1: return [a - b for a, b in zip(Bk, Bl)]
    if q == -1: return [a + b for a, b in zip(Bk, Bl)]
    return [a - q * b for a, b in zip(Bk, Bl)]

def fp_unimodular_prereduce(basis, delta_fp, max_swaps=4000):
    n=len(basis); B=[list(row) for row in basis]
    mu=[[0.0]*n for _ in range(n)]; Bnorm=[0.0]*n; gs=[None]*n
    isfinite=math.isfinite
    def recompute_gs_all():
        for i in range(n):
            vi=[float(x) for x in B[i]]; mi=mu[i]
            for j in range(i):
                bn=Bnorm[j]
                if bn<=1e-12 or not isfinite(bn): return False
                gj=gs[j]; c=sum(map(lambda a,b:a*b, vi,gj))/bn
                if not isfinite(c): return False
                mi[j]=c
                if c!=0.0: vi=[a-c*b for a,b in zip(vi,gj)]
            gs[i]=vi; bn_i=sum(map(lambda a,b:a*b,vi,vi))
            if not isfinite(bn_i) or bn_i<=1e-12: return False
            Bnorm[i]=bn_i
        return True
    if not recompute_gs_all(): return B
    k=1; swaps=0
    while k<n and swaps<max_swaps:
        mk=mu[k]; c=mk[k-1]
        if not isfinite(c) or abs(c)>1e14: break
        if abs(c)>0.5:
            q=int(round(c))
            if q!=0:
                B[k]=sub_scaled(B[k],B[k-1],q); mk[k-1]-=q
                ml=mu[k-1]
                for j in range(k-1): mk[j]-=q*ml[j]
        mk_prev=mk[k-1]
        if Bnorm[k] < (delta_fp - mk_prev*mk_prev)*Bnorm[k-1]:
            B[k],B[k-1]=B[k-1],B[k]; swaps+=1
            mu_old=mk_prev; bn_k1=Bnorm[k-1]
            bn_new=Bnorm[k]+mu_old*mu_old*bn_k1
            if bn_new<=1e-12 or not isfinite(bn_new): break
            mu_new=mu_old*bn_k1/bn_new
            Bnorm[k]=Bnorm[k]*bn_k1/bn_new; Bnorm[k-1]=bn_new
            mk[k-1]=mu_new; ml=mu[k-1]
            for j in range(k-1): mk[j],ml[j]=ml[j],mk[j]
            for i in range(k+1,n):
                mi=mu[i]; t_val=mi[k]
                mi[k]=mi[k-1]-mu_old*t_val
                mi[k-1]=t_val+mu_new*mi[k]
            if swaps%500==0:
                if not recompute_gs_all(): break
            k=k-1 if k>1 else 1
        else:
            aborted=False
            for l in range(k-2,-1,-1):
                cl=mk[l]
                if not isfinite(cl) or abs(cl)>1e14: aborted=True; break
                if abs(cl)>0.5:
                    q=int(round(cl))
                    if q!=0:
                        B[k]=sub_scaled(B[k],B[l],q); mk[l]-=q
                        ml=mu[l]
                        for j in range(l): mk[j]-=q*ml[j]
            if aborted: break
            k+=1
    return B

def init_gso(B):
    n=len(B); d=[1]*(n+1); lam=[[0]*n for _ in range(n)]
    for i in range(n):
        Bi=B[i]; li=lam[i]
        for j in range(i+1):
            u=sum(map(lambda a,b:a*b,Bi,B[j])); lj=lam[j]
            for k in range(j): u=(d[k+1]*u-li[k]*lj[k])//d[k]
            if j<i: li[j]=u
            else: d[i+1]=u
    return d,lam

def size_reduce(B,d,lam,k,l):
    lk=lam[k]; v=lk[l]; dl1=d[l+1]
    if 2*abs(v)>dl1:
        q=round_div(v,dl1)
        B[k]=sub_scaled(B[k],B[l],q); lk[l]=v-q*dl1
        ll=lam[l]
        for j in range(l): lk[j]-=q*ll[j]

def de_weger_lll(basis, delta_num, delta_den, delta_fp, deep=False, verbose=False, pre=True, mode='largest_pi'):
    if pre: basis=fp_unimodular_prereduce(basis, delta_fp)
    n=len(basis); B=[list(row) for row in basis]
    d,lam=init_gso(B)
    k=1; swaps=0; inserts=0
    while k<n:
        size_reduce(B,d,lam,k,k-1)
        lk_prev=lam[k][k-1]
        if delta_den*(d[k+1]*d[k-1]+lk_prev*lk_prev) < delta_num*d[k]*d[k]:
            # Lovasz fails: deep insertion or swap
            if deep:
                mu,bs=fraction_gs(B)
                bk2=bs[k]+sum(mu[k][j]**2*bs[j] for j in range(k))
                cand=None
                if mode=='largest_pi':
                    rng=range(k-1,-1,-1)
                    for i in rng:
                        pi2=bk2-sum(mu[k][j]**2*bs[j] for j in range(i))
                        if pi2 < Fraction(delta_num,delta_den)*bs[i]: cand=i; break
                elif mode=='smallest_pi':
                    for i in range(0,k):
                        pi2=bk2-sum(mu[k][j]**2*bs[j] for j in range(i))
                        if pi2 < Fraction(delta_num,delta_den)*bs[i]: cand=i; break
                elif mode=='largest_norm':
                    for i in range(k-1,-1,-1):
                        if bs[i] > bs[k]/Fraction(delta_num,delta_den): cand=i; break
                elif mode=='smallest_norm':
                    for i in range(0,k):
                        if bs[i] > bs[k]/Fraction(delta_num,delta_den): cand=i; break
                elif mode=='largest_pi2':
                    # projection onto span of first i (small part)
                    for i in range(k-1,-1,-1):
                        pi2=sum(mu[k][j]**2*bs[j] for j in range(i))
                        if pi2 < Fraction(delta_num,delta_den)*bs[i]: cand=i; break
                if cand is not None and cand != k-1:
                    row=B.pop(k); B.insert(cand,row)
                    d,lam=init_gso(B)
                    inserts+=1
                    k=cand if cand>0 else 1
                    continue
            # swap
            B[k],B[k-1]=B[k-1],B[k]
            lk=lam[k]; lm=lam[k-1]
            for j in range(k-1): lk[j],lm[j]=lm[j],lk[j]
            dk_old=d[k]; dk_new=(d[k+1]*d[k-1]+lk_prev*lk_prev)//dk_old
            dk1=d[k+1]
            for i in range(k+1,n):
                li=lam[i]; t=li[k]
                li[k]=(dk1*li[k-1]-lk_prev*t)//dk_old
                li[k-1]=(dk_new*t+lk_prev*li[k])//dk1
            d[k]=dk_new; swaps+=1
            k=k-1 if k>1 else 1
        else:
            for l in range(k-2,-1,-1): size_reduce(B,d,lam,k,l)
            k+=1
    # verify LLL conditions
    ok=True
    for i in range(1,n):
        li=lam[i]
        if delta_den*(d[i+1]*d[i-1]+li[i-1]*li[i-1]) < delta_num*d[i]*d[i]: ok=False
        for j in range(i):
            if 2*abs(li[j])>d[j+1]: ok=False
    return B, ok, swaps, inserts

def fraction_gs(B):
    n=len(B)
    mu=[[Fraction(0) for _ in range(n)] for _ in range(n)]
    bs=[Fraction(0) for _ in range(n)]
    for i in range(n):
        vi=[Fraction(x) for x in B[i]]
        for j in range(i):
            if bs[j]==0: continue
            c=sum(vi[t]*Fraction(B[j][t]) for t in range(len(B[i])))/bs[j]
            mu[i][j]=c
            vi=[vi[t]-c*Fraction(B[j][t]) for t in range(len(B[i]))]
        bs[i]=sum(x*x for x in vi)
    return mu,bs

# ---- HNP construction from reference ----
def build_hnp_kannan_basis(sigs, ell, r):
    m=len(sigs); B_bound=r>>ell; half_B=B_bound>>1; S=1<<(ell+1); W=r>>1
    dim=m+2; basis=[[0]*dim for _ in range(dim)]
    for i in range(m): basis[i][i]=S*r
    for i,(h,rs,ss) in enumerate(sigs):
        inv_s=pow(ss,-1,r); t_i=(rs*inv_s)%r; a_i=(-h*inv_s)%r; a_c=(a_i+half_B)%r
        basis[m][i]=S*t_i; basis[m+1][i]=-S*a_c
    basis[m][m]=1; basis[m+1][m+1]=W
    return basis,W

def recover_key_from_reduced(red,m,W,r,G,Q,p):
    for row in red:
        emb=row[m+1]
        if emb==W: cand=row[m]%r
        elif emb==-W: cand=(-row[m])%r
        else: continue
        if cand!=0 and ec_mul_unreduced(cand,G,p)==Q: return cand
    return None

# EC helpers (copied math)
p=281474976710143; r=281474965731367; a=0; b=5; G=(3,208469848170238)
def ec_add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    if P==Q:
        if y1%p==0: return None
        lm=(3*x1*x1)*pow((2*y1)%p,-1,p)%p
    else: lm=(y2-y1)*pow((x2-x1)%p,-1,p)%p
    x3=(lm*lm-x1-x2)%p; y3=(lm*(x1-x3)-y1)%p
    return (x3,y3)
def ec_mul_unreduced(k,P,p=None):
    if k==0 or P is None: return None
    R=(1,1,0)
    # use affine for simplicity in prototype
    R=None
    while k>0:
        if k&1: R=ec_add(R,P)
        P=ec_add(P,P); k>>=1
    return R

def make_trial(m, ell, seed):
    rnd=random.Random(seed)
    d=rnd.randrange(2,r-1); Q=ec_mul_unreduced(d,G)
    B_bound=r>>ell; sigs=[]
    while len(sigs)<m:
        h=rnd.randrange(1,r); k=rnd.randrange(1,B_bound)
        R=ec_mul_unreduced(k,G)
        if R is None: continue
        rs=R[0]%r
        if rs==0: continue
        ss=pow(k,-1,r)*(h+d*rs)%r
        if ss==0: continue
        sigs.append((h,rs,ss))
    return d,Q,sigs

def run(m, ell, seed, deep, mode='largest_pi'):
    d,Q,sigs=make_trial(m,ell,seed)
    basis,W=build_hnp_kannan_basis(sigs,ell,r)
    # Stage 1 LLL(3/4) with float prereduce
    red1,ok1,_,_=de_weger_lll(basis,3,4,0.76,deep=False,pre=False)
    # Stage 2
    if deep:
        red2,ok2,sw,ins=de_weger_lll(red1,99,100,0.992,deep=True,pre=False)
    else:
        red2,ok2,sw,ins=de_weger_lll(red1,99,100,0.992,deep=False,pre=False)
    rec=recover_key_from_reduced(red2,m,W,r,G,Q,p)
    return rec==d, ok1, ok2, sw, ins

if __name__=='__main__':
    import sys
    import argparse
    ap=argparse.ArgumentParser(); ap.add_argument('--deep',action='store_true'); ap.add_argument('--mode',default='largest_pi'); ap.add_argument('--m',default='25,27,29,31'); ap.add_argument('--N',type=int,default=10); ap.add_argument('--base',type=int,default=20000)
    args=ap.parse_args()
    for m in [int(x) for x in args.m.split(',')]:
        ok=0; toks=0; t0=time.time()
        for s in range(args.N):
            good,ok1,ok2,sw,ins=run(m,2,args.base+s,args.deep,args.mode)
            ok+=good; toks+=sw+ins
        print(('DEEP:'+args.mode) if args.deep else 'STD', 'm',m,'ok',ok,'/'+str(args.N),'time',round(time.time()-t0,2),'ops',toks)
