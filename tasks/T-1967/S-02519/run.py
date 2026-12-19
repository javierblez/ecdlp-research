import json,subprocess
from concurrent.futures import ThreadPoolExecutor
CS=json.load(open("curves.json"))
JS=(64,128,256,512); NS=30; CAPM=100
def job(a):
    A,bits,ci,J=a
    c=CS[("1728" if A==4 else "0")+f"_{bits}"][ci]
    aux={2:0,3:c.get("beta"),4:c.get("i")}[A]
    jseed=A*10**9+bits*10**6+ci*1000+J; seed0=A*10**9+bits*10**6+ci*1000
    o=subprocess.run(["./walk",str(A),str(c["p"]),str(c["a"]),str(c["r"]),str(aux),str(c["P"][0]),str(c["P"][1]),str(J),str(jseed),str(seed0),str(NS),str(CAPM)],capture_output=True,text=True)
    assert o.returncode==0,o.stderr
    return [[A,bits,J,ci]+[int(v) for v in l.split()] for l in o.stdout.splitlines()]
jobs=[(A,b,ci,J) for A in (2,3,4) for b in (40,44) for J in JS for ci in range(20)]
with ThreadPoolExecutor(10) as ex: res=[r for out in ex.map(job,jobs) for r in out]
json.dump(res,open("raw.json","w"),separators=(",",":")); print(len(res))
