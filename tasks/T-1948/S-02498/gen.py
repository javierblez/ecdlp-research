import json,sys
exec(open('gen_j0.py').read().split('if __name__')[0])
allv=make_instances(40,20,40,194840)
with open("instances40.txt","w") as f:
    for i,d in enumerate(allv):
        f.write("%d %d %d %d %d %d %d %d %d %d %d\n"%(i,d['p'],d['b'],d['r'],d['P'][0],d['P'][1],d['Q'][0],d['Q'][1],d['beta'],d['lam'],d['seed']))
print(len(allv))
