import json, math
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1 if i==2 else 2
    return True
roots=0; viol=0; eq=[]; min_ratio=10**9
for r in range(7,5000):
    if not is_prime(r) or r%3!=1: continue
    for lam in range(r):
        if (lam*lam+lam+1)%r==0:
            roots+=1
            N=lam*lam+lam+1  # eisensteinNorm(lam,-1)
            if not (r<=N and r<=2*N): viol+=1
            if N==r: eq.append((r,lam))
            min_ratio=min(min_ratio,N/r)
# pseudo-Mersenne context examples p=2^k-c, k=2 mod 3, small c, p prime
pm=[]
for k in range(5,32,3):
    for c in range(1,64):
        p=2**k-c
        if is_prime(p): pm.append((k,c,p)); break
print(json.dumps({"ok":viol==0,"roots_checked":roots,"violations":viol,"min_N_over_r":min_ratio,"equality_cases_first5":eq[:5],"pseudo_mersenne_examples":pm[:6]}))
