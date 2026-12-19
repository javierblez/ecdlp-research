import json,sys
exec(open('gen_j0.py').read().split('if __name__')[0])
for bits,seed in ((36,183236),(40,183240),(44,183244)):
    allv=make_instances(bits,20,8,seed)
    with open("instances%d.txt"%bits,"w") as f:
        for i,d in enumerate(allv):
            f.write("%d %d %d %d %d %d %d %d %d %d %d\n"%(i,d['p'],d['b'],d['r'],d['P'][0],d['P'][1],d['Q'][0],d['Q'][1],d['beta'],d['lam'],d['seed']))
    print(bits,len(allv))
