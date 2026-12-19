import json,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
CS=json.load(open("curves.json"))
NS=30
Js=[int(x) for x in sys.argv[2].split(",")]
def job(a):
    A,bits,ci,J=a
    c=CS[f"0_{bits}"][ci]
    jseed=A*10**9+bits*10**6+ci*1000+J; seed0=A*10**9+bits*10**6+ci*1000
    o=subprocess.run(["./walk",str(A),str(c["p"]),str(c["a"]),str(c["r"]),str(c["beta"]),str(c["P"][0]),str(c["P"][1]),str(J),str(jseed),str(seed0),str(NS),str(10*J)],capture_output=True,text=True)
    assert o.returncode==0,o.stderr
    return [[A,bits,J,ci]+[int(v) for v in l.split()] for l in o.stdout.splitlines()]
jobs=[(3,b,ci,J) for b in (40,44) for J in Js for ci in range(20)]
with ThreadPoolExecutor(int(sys.argv[1])) as ex: res=[r for out in ex.map(job,jobs) for r in out]
json.dump(res,open(f"raw_a3_{sys.argv[2].replace(',','_')}.json","w"),separators=(",",":")); print(len(res))
