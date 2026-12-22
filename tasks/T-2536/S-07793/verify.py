import random, math, json, statistics, sys
def isprime(n):
    if n<2:return False
    i=2
    while i*i<=n:
        if n%i==0:return False
        i+=1
    return True
def primes_for(bits,seed):
    rng=random.Random(seed*100+bits);lo=1<<(bits-1);hi=(1<<bits)-1
    ps=[]
    while len(ps)<8:
        p=rng.randrange(lo,hi)|1
        if isprime(p) and p not in ps:ps.append(p)
    return sorted(ps)
def lam2(S,r,sym):
    T=[math.cos(2*math.pi*j/r) for j in range(r)];Ts=[math.sin(2*math.pi*j/r) for j in range(r)]
    best=0.0
    if sym:
        for k in range(1,(r-1)//2+1):
            c=0.0
            for a in S:c+=T[(k*a)%r]
            c=abs(c)/len(S)
            if c>best:best=c
    else:
        m=len(S)
        for k in range(1,(r-1)//2+1):
            c=0.0;s=0.0
            for a in S:
                j=(k*a)%r;c+=T[j];s+=Ts[j]
            v=math.sqrt(c*c+s*s)/m
            if v>best:best=v
    return best
def is_sidon(S,r):
    d=set()
    for i in S:
        for j in S:
            if i!=j:
                x=(i-j)%r
                if x in d:return False
                d.add(x)
    return True
def sidon(r,m,rng):
    for _ in range(300):
        S=[];d=set();tries=0
        while len(S)<m and tries<4000:
            tries+=1;a=rng.randrange(r)
            if a in S:continue
            nd=set();ok=True
            for b in S:
                for x in ((a-b)%r,(b-a)%r):
                    if x in d or x in nd:ok=False;break
                    nd.add(x)
                if not ok:break
            if ok:S.append(a);d|=nd
        if len(S)==m:return S
    return None
def sym(S,r):return list(S)+[(-a)%r for a in S]
def cell(r,m,seed):
    rng=random.Random(seed)
    S=sidon(r,m,rng)
    if S is None:return None
    assert is_sidon(S,r)
    rs=[rng.sample(range(r),m) for _ in range(100)]
    out={}
    for name in ("directed","symmetric"):
        f=(lambda X:X) if name=="directed" else (lambda X:sym(X,r))
        ssym=(name=="symmetric")
        gs=1-lam2(f(S),r,ssym)
        gr=sorted(1-lam2(f(X),r,ssym) for X in rs)
        med=(gr[49]+gr[50])/2
        out[name]={"gap_sidon":gs,"gap_med":med,"ratio":gs/med,"beats":gs>med}
    return out
def wilson(k,n,z=1.96):
    ph=k/n;d=1+z*z/n;c=(ph+z*z/(2*n))/d;h=z*math.sqrt(ph*(1-ph)/n+z*z/(4*n*n))/d
    return c-h,c+h

R14=__import__("json").loads('{"14,9041,8":{"directed":{"gap_sidon":0.09558693671049434,"gap_med":0.09083577218842848,"ratio":1.0523049940304368,"beats":true},"symmetric":{"gap_sidon":0.13190890726408844,"gap_med":0.1554564282095371,"ratio":0.8485265536031141,"beats":false}},"14,9041,16":{"directed":{"gap_sidon":0.2324705584066894,"gap_med":0.30743852741438243,"ratio":0.7561529791396407,"beats":false},"symmetric":{"gap_sidon":0.4155541014501065,"gap_med":0.3668950851281477,"ratio":1.1326237889094735,"beats":true}},"14,9041,32":{"directed":{"gap_sidon":0.49021639513551596,"gap_med":0.49404042175476676,"ratio":0.9922596887807917,"beats":false},"symmetric":{"gap_sidon":0.5759724166184896,"gap_med":0.541416028373884,"ratio":1.0638259424058685,"beats":true}},"14,10457,8":{"directed":{"gap_sidon":0.06902196719315268,"gap_med":0.08729684277569427,"ratio":0.7906582299946614,"beats":false},"symmetric":{"gap_sidon":0.07092441666950755,"gap_med":0.13992051442843345,"ratio":0.5068907655123294,"beats":false}},"14,10457,16":{"directed":{"gap_sidon":0.17904370021865346,"gap_med":0.2949081650682743,"ratio":0.6071167957564112,"beats":false},"symmetric":{"gap_sidon":0.35394045592604384,"gap_med":0.360251218752808,"ratio":0.9824823276140131,"beats":false}},"14,10457,32":{"directed":{"gap_sidon":0.5090957595349098,"gap_med":0.48660076080196557,"ratio":1.0462288605876207,"beats":true},"symmetric":{"gap_sidon":0.5394981540988746,"gap_med":0.5251604325050667,"ratio":1.0273016029128765,"beats":true}},"14,10607,8":{"directed":{"gap_sidon":0.1005401700227595,"gap_med":0.08602161443554907,"ratio":1.168777994722342,"beats":true},"symmetric":{"gap_sidon":0.12945938596611106,"gap_med":0.14619681820708896,"ratio":0.8855143877531644,"beats":false}},"14,10607,16":{"directed":{"gap_sidon":0.31185136805273284,"gap_med":0.29873902755553283,"ratio":1.0438922915579303,"beats":true},"symmetric":{"gap_sidon":0.342516279545962,"gap_med":0.36113499927157755,"ratio":0.9484438789838421,"beats":false}},"14,10607,32":{"directed":{"gap_sidon":0.4796049317775676,"gap_med":0.4834338865523995,"ratio":0.9920796723578108,"beats":false},"symmetric":{"gap_sidon":0.5644282472309162,"gap_med":0.5353364229370159,"ratio":1.054343069231669,"beats":true}},"14,14969,8":{"directed":{"gap_sidon":0.09092470664678654,"gap_med":0.07646962583472011,"ratio":1.1890303588422066,"beats":true},"symmetric":{"gap_sidon":0.20133649239589557,"gap_med":0.1404110195417338,"ratio":1.4339080583063009,"beats":true}},"14,14969,16":{"directed":{"gap_sidon":0.294809971893081,"gap_med":0.2910182218836177,"ratio":1.013029252893242,"beats":true},"symmetric":{"gap_sidon":0.35526594291854496,"gap_med":0.3511688790697723,"ratio":1.0116669331850408,"beats":true}},"14,14969,32":{"directed":{"gap_sidon":0.471827081450343,"gap_med":0.47830896980857157,"ratio":0.9864483236414682,"beats":false},"symmetric":{"gap_sidon":0.570225531627901,"gap_med":0.5269345677421495,"ratio":1.0821562420382629,"beats":true}},"14,15161,8":{"directed":{"gap_sidon":0.08012546514104413,"gap_med":0.07863617522222577,"ratio":1.0189389923226764,"beats":true},"symmetric":{"gap_sidon":0.10949882776720055,"gap_med":0.13186273395381903,"ratio":0.8304001023181365,"beats":false}},"14,15161,16":{"directed":{"gap_sidon":0.2710479412207746,"gap_med":0.27904133464140074,"ratio":0.9713540883435834,"beats":false},"symmetric":{"gap_sidon":0.27350962026601966,"gap_med":0.33832426288668116,"ratio":0.8084244917356973,"beats":false}},"14,15161,32":{"directed":{"gap_sidon":0.5100834278193404,"gap_med":0.47547834433941644,"ratio":1.072779515390971,"beats":true},"symmetric":{"gap_sidon":0.5575350774285548,"gap_med":0.5226208398716776,"ratio":1.0668060568833226,"beats":true}},"14,15287,8":{"directed":{"gap_sidon":0.09676717757109965,"gap_med":0.0792875225849643,"ratio":1.2204590888484905,"beats":true},"symmetric":{"gap_sidon":0.17723153468739838,"gap_med":0.14456284872274272,"ratio":1.2259825830307964,"beats":true}},"14,15287,16":{"directed":{"gap_sidon":0.311525198076154,"gap_med":0.28951497017037076,"ratio":1.076024489831496,"beats":true},"symmetric":{"gap_sidon":0.34868448909045124,"gap_med":0.35250925019552476,"ratio":0.9891498986113072,"beats":false}},"14,15287,32":{"directed":{"gap_sidon":0.5090289098882265,"gap_med":0.4745397667669539,"ratio":1.0726791420585202,"beats":true},"symmetric":{"gap_sidon":0.5172651560424625,"gap_med":0.5263288713419076,"ratio":0.9827793689593036,"beats":false}},"14,15859,8":{"directed":{"gap_sidon":0.05041796031812873,"gap_med":0.08275836052040503,"ratio":0.6092189357194624,"beats":false},"symmetric":{"gap_sidon":0.1299494342566747,"gap_med":0.13892050390520805,"ratio":0.9354229980719425,"beats":false}},"14,15859,16":{"directed":{"gap_sidon":0.31098588687258644,"gap_med":0.2861271520134748,"ratio":1.0868800275827755,"beats":true},"symmetric":{"gap_sidon":0.36921475561272865,"gap_med":0.3422686329292319,"ratio":1.0787279934269296,"beats":true}},"14,15859,32":{"directed":{"gap_sidon":0.49913973549524704,"gap_med":0.46985564284276354,"ratio":1.0623257230142138,"beats":true},"symmetric":{"gap_sidon":0.5097866128700166,"gap_med":0.5188921174515121,"ratio":0.9824520275501268,"beats":false}},"14,16189,8":{"directed":{"gap_sidon":0.09458894885630931,"gap_med":0.07955496274379109,"ratio":1.1889760939356553,"beats":true},"symmetric":{"gap_sidon":0.148584334885684,"gap_med":0.13626220798312594,"ratio":1.0904295261682828,"beats":true}},"14,16189,16":{"directed":{"gap_sidon":0.2902677948694733,"gap_med":0.28660488503743375,"ratio":1.0127803468233318,"beats":true},"symmetric":{"gap_sidon":0.34149582176127447,"gap_med":0.3378344632589712,"ratio":1.0108377294222248,"beats":true}},"14,16189,32":{"directed":{"gap_sidon":0.5047130717930188,"gap_med":0.47582971839207716,"ratio":1.0607010287178873,"beats":true},"symmetric":{"gap_sidon":0.5558270896197441,"gap_med":0.5195501960410834,"ratio":1.0698236548750952,"beats":true}}}')
import json,statistics
R={}
for b in (10,12):
    for r in primes_for(b,2536):
        for m in (8,16,32):
            R[f"{b},{r},{m}"]=cell(r,m,r*37+m)
R.update(R14)
out={}
for var in ("directed","symmetric"):
    rows=[v[var] for v in R.values() if v]
    n=len(rows);b=sum(x["beats"] for x in rows);g=sum(x["ratio"]>=1.10 for x in rows)
    med=statistics.median(x["ratio"] for x in rows);lo,hi=wilson(g,n)
    out[var]={"cells":n,"median_ratio":round(med,3),"beats":b,"ratio_ge_1.10":g,"wilson_lb":round(lo,3),
      "supports":(g/n>=0.75 and lo>0.60),"refutes":(med<=1.03 or b/n<0.55)}
infeasible=sum(v is None for v in R.values())
print("ECDLP_RESULT_JSON: "+json.dumps({"by_variant":out,"infeasible_cells":infeasible,"note":"10 and 12 bit recomputed here; 14 bit embedded from local run","no_sub_sqrt_claim":True}))
