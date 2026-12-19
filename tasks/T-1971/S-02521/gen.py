import sys
from gen_j0 import make_instances
allv = make_instances(44, 6, 2500, 1971)
with open("instances44.txt", "w") as f:
    for i, d in enumerate(allv):
        f.write("%d %d %d %d %d %d %d %d %d %d %d\n" % (i, d['p'], d['b'], d['r'], d['P'][0], d['P'][1], d['Q'][0], d['Q'][1], d['beta'], d['lam'], d['seed']))
print(len(allv))
