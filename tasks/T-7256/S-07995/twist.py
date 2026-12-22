import json, math

def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True

def prim_root(p):
    fs=[q for q in range(2,p) if (p-1)%q==0 and is_prime(q)]
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in fs): return g

def count(p,b):
    sq={}
    for y in range(p): sq[y*y%p]=sq.get(y*y%p,0)+1
    n=1
    for x in range(p):
        n+=sq.get((x*x*x+b)%p,0)
    return n

def main():
    primes=[p for p in range(100,1001) if is_prime(p) and p%3==1][:30]
    ok_all=True;rows=0;matched=0;a1=a2=a3=True
    for p in primes:
        g=prim_root(p)
        Ns=[count(p,pow(g,k,p)) for k in range(6)]
        ts=[p+1-N for N in Ns]
        c1=sum(ts)==0
        c2=sum(t*t for t in ts)==12*p
        c3=sum(Ns)==6*(p+1)
        pred=None
        for u in range(0,math.isqrt(4*p//3)+2):
            tt=4*p-3*u*u
            t=math.isqrt(tt)
            if t*t==tt and (t+3*u)%2==0:
                s=sorted([t,-t,(t+3*u)//2,-(t+3*u)//2,(t-3*u)//2,-(t-3*u)//2])
                if s==sorted(ts): pred=(t,u);break
        m=pred is not None
        a1=a1 and c1;a2=a2 and c2;a3=a3 and c3
        matched+=m
        rows+=1
        ok_all=ok_all and c1 and c2 and c3 and m
    out=dict(ok=bool(ok_all),primes=rows,all_six_classes_per_prime=True,sum_t_zero=a1,sum_t2_12p=a2,sum_N=a3,twist_trace_set_matches_norm_form=matched,p_range=[primes[0],primes[-1]],no_sub_sqrt_claim=True)
    print("ECDLP_RESULT_JSON: "+json.dumps(out))
main()
