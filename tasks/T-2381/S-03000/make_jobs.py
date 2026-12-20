primes=[int(x) for x in open('primes_t2381.txt').read().split()]
def sm64(x):
    M=(1<<64)-1
    x=(x+0x9E3779B97F4A7C15)&M
    x=((x^(x>>30))*0xBF58476D1CE4E5B9)&M
    x=((x^(x>>27))*0x94D049BB133111EB)&M
    return x^(x>>31)
SEED_BASE=23810000
NINST=100
lines=[]; cell=0
for J in (8,16,32,64):
    for DB in (4,10):
        for pi,r in enumerate(primes):
            for inst in range(NINST):
                seed=SEED_BASE + pi*1000 + inst
                n=1 + (sm64(seed ^ 0x4E554D31) % (r-2))
                for mode in (0,1,2,4):
                    lines.append(f"{cell}\t{pi}\t{inst}\t{J}\t{DB}\t{mode}\t{r}\t{n}\t{seed}\t8")
        cell+=1
open('jobs_t2381.tsv','w').write('\n'.join(lines)+'\n')
print("jobs",len(lines))
