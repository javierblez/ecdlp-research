"""Check residual discriminants by binary forms, independently of the group-count prediction."""
import json
from collections import Counter
from plane import O, fixtures


def basis(line,F):
    a,b,c = line
    if a:
        return (F.neg[b],1,0),(F.neg[c],0,1)
    if b:
        return (1,0,0),(0,F.neg[c],1)
    return (1,0,0),(0,1,0)


def disc(E,P,V):
    F = E.F
    linear = F.dot(E.gradient(P),V)
    cross = F.dot(E.gradient(V),P)
    cubic = E.form(V)
    return F.sum(F.prod(cross,cross),F.neg[F.prod(4%F.p,linear,cubic)])


def sign(d,F):
    return 0 if not d else (1 if d in F.squares else -1)


def run():
    models = pencils = lines = 0
    halving_sizes = set()
    tangent_signs = set()
    examples = []
    for E in fixtures():
        F, N = E.F, len(E.points)
        heads = Counter(E.add(R,R) for R in E.points)
        torsion2 = heads[O]
        assert len(heads)*torsion2==N
        all_lines = F.lines()
        ex = {}
        for P in E.points:
            negative = O if P==O else (P[0],F.neg[P[1]],1)
            H = heads[negative]
            halving_sizes.add(H)
            pencil = [l for l in all_lines if F.dot(P,l)==0]
            assert len(pencil)==F.q+1
            counts = Counter()
            tan = E.tangent(P)
            is_flex = E.add(E.add(P,P),P)==O
            for l in pencil:
                v,w = basis(l,F)
                V = v if F.normalize(v)!=F.normalize(P) else w
                assert F.dot(l,V)==0 and F.normalize(V)!=F.normalize(P)
                s = sign(disc(E,P,V),F)
                # Another basis preserving P: invariance of square class.
                other = tuple(F.sum(x,F.prod(2,y)) for x,y in zip(P,V))
                assert s==sign(disc(E,P,other),F)
                if l==tan:
                    assert s==(0 if is_flex else 1)
                    tangent_signs.add(s)
                counts[s] += 1
            assert 2*counts[1]==N-H and counts[0]==H
            assert 2*counts[-1]==2*(F.q+1)-N-H
            assert counts[1]-counts[-1]==N-F.q-1
            if (F.q,E.a,E.b)==(5,1,0) and H not in ex:
                ex[H]=dict(P=P,H=H,split=counts[1],ramified=counts[0],irreducible=counts[-1])
            pencils += 1
            lines += len(pencil)
        if ex:
            examples.extend(ex.values())
        models += 1
    print(json.dumps(dict(ok=True,models=models,pencils=pencils,pencil_lines=lines,
                          halving_counts=sorted(halving_sizes),tangent_signs=sorted(tangent_signs),
                          examples=examples),separators=(',',':')))


if __name__=='__main__':
    run()
