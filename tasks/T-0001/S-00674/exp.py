import json,math,random
I={
1:dict(p=16417519,a=10228913,b=11336049,P=(652033,2706993),Q=(5663872,15656523),n=16411033),
2:dict(p=2705429201,a=2326774431,b=562455903,P=(1058556315,2126765909),Q=(93185477,1999083140),n=676359617),
3:dict(p=754188828643,a=185973664824,b=18222390091,P=(388651009367,431926850782),Q=(100638156030,237581493233),n=754189915343),
}
def add(c,A,B):
    p=c['p']
    if A is None:return B
    if B is None:return A
    x1,y1=A;x2,y2=B
    if x1==x2:
        if (y1+y2)%p==0:return None
        l=(3*x1*x1+c['a'])*pow(2*y1,-1,p)%p
    else:l=(y2-y1)*pow(x2-x1,-1,p)%p
    x=(l*l-x1-x2)%p
    return (x,(l*(x1-x)-y1)%p)
def mul(c,k,A):
    R=None
    while k:
        if k&1:R=add(c,R,A)
        A=add(c,A,A);k>>=1
    return R
def bsgs(c):
    n=c['n'];m=math.isqrt(n)+1;P=c['P'];Q=c['Q'];p=c['p']
    T={};R=None
    for j in range(m):
        T[R]=j;R=add(c,R,P)
    negmP=mul(c,m,(P[0],(-P[1])%p));G=Q
    for i in range(m+1):
        if G in T:return (i*m+T[G])%n,m+i
        G=add(c,G,negmP)
out={}
for i,c in I.items():
    p=c['p']
    assert (c['P'][1]**2-c['P'][0]**3-c['a']*c['P'][0]-c['b'])%p==0
    assert (c['Q'][1]**2-c['Q'][0]**3-c['a']*c['Q'][0]-c['b'])%p==0
    assert mul(c,c['n'],c['P']) is None
    if i<3:
        k,st=bsgs(c);assert mul(c,k,c['P'])==c['Q'];out['I%d'%i]=dict(k=k,group_ops=st+int(math.isqrt(c['n']))+1,sqrt_n=round(math.sqrt(c['n'])))
    else:
        k=472249197935;assert mul(c,k,c['P'])==c['Q'];out['I3']=dict(k=k,verified_claim=True)
print(json.dumps(out))
