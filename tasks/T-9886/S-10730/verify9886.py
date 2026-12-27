import json
def orbits(p,b):
    beta=next(pow(g,(p-1)//3,p) for g in range(2,200) if pow(g,(p-1)//3,p)!=1)
    assert (beta*beta+beta+1)%p==0 and beta!=1
    X=[x for x in range(p) if pow((x**3+b)%p,(p-1)//2,p) in (0,1)]
    Xs=set(X); seen=set(); sizes={}; bad=0
    for x in X:
        if (beta*x)%p not in Xs: bad+=1
        if x in seen: continue
        orb={x,(beta*x)%p,(beta*beta*x)%p}
        if not orb<=Xs: bad+=1
        if len({pow(y,3,p) for y in orb})!=1: bad+=1
        if len(orb)==1 and x!=0: bad+=1
        if len(orb) not in (1,3): bad+=1
        sizes[len(orb)]=sizes.get(len(orb),0)+1; seen|=orb
    if seen!=Xs: bad+=1
    return {"p":p,"b":b,"beta":beta,"x_set":len(X),"orbit_sizes":{str(k):v for k,v in sorted(sizes.items())},"bad":bad}
rows=[orbits(p,b) for p,b in [(7,2),(13,5),(31,3),(1009,11),(65521,17)]]
res={"ok":all(r["bad"]==0 for r in rows),"violations":sum(r["bad"] for r in rows),"curves":rows}
print("ECDLP_RESULT_JSON: "+json.dumps(res,sort_keys=True))
