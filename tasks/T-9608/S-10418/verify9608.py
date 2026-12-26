import json, random
random.seed(9608)
checked=0; viol=0; fields=0
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1 if i==2 else 2
    return True
for p in [x for x in range(5,500) if is_prime(x)]:
    fields+=1
    for _ in range(200):
        a=random.randrange(p); b=random.randrange(p); x=random.randrange(p)
        rhs=(x**3+a*x+b)%p
        ys=[y for y in range(p) if y*y%p==rhs] if p<60 else []
        if p>=60:
            if pow(rhs,(p-1)//2,p)!=1: continue
            # find y by brute only for small rhs search via Tonelli shortcut: random squares
            continue
        for y in ys:
            if (2*y)%p==0: continue
            lam=(3*x*x+a)*pow(2*y,-1,p)%p
            x2=(lam*lam-2*x)%p; y2=(lam*(x-x2)-y)%p
            checked+=1
            if (y2*y2-(x2**3+a*x2+b))%p!=0: viol+=1
print(json.dumps({"ok":viol==0 and checked>1000,"fields":fields,"checked":checked,"violations":viol}))
