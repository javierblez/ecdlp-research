"""Small prime and quadratic fields, plane incidences, and the cubic group law."""
from itertools import product


O = (0, 1, 0)


class Field:
    def __init__(self, p, extension=False):
        self.p = p
        self.q = p*p if extension else p
        self.elements = range(self.q)
        # Encode x+y*w as x+p*y, with w^2 equal to a nonsquare.
        n = next(i for i in range(2,p) if pow(i,(p-1)//2,p) != 1)
        def pack(x,y):
            return (x % p) + p*(y % p)
        self.plus = [[pack(x%p+y%p,x//p+y//p) for y in self.elements] for x in self.elements]
        self.neg = [pack(-x%p,-(x//p)) for x in self.elements]
        self.times = [[pack((x%p)*(y%p)+n*(x//p)*(y//p), (x%p)*(y//p)+(x//p)*(y%p))
                       for y in self.elements] for x in self.elements]
        self.inv = [None] + [self.times[x].index(1) for x in range(1,self.q)]
        self.squares = {self.times[x][x] for x in self.elements if x}

    def sum(self,*xs):
        value = 0
        for x in xs:
            value = self.plus[value][x]
        return value

    def prod(self,*xs):
        value = 1
        for x in xs:
            value = self.times[value][x]
        return value

    def dot(self,u,v):
        return self.sum(*(self.times[x][y] for x,y in zip(u,v)))

    def normalize(self,point):
        scale = next(x for x in point if x)
        return tuple(self.times[x][self.inv[scale]] for x in point)

    def lines(self):
        return ([(1,a,b) for a,b in product(self.elements,repeat=2)]
                + [(0,1,c) for c in self.elements] + [(0,0,1)])


class Cubic:
    def __init__(self,F,a,b):
        self.F, self.a, self.b = F, a, b
        self.points = [O] + [(x,y,1) for x,y in product(F.elements,repeat=2)
                             if self.form((x,y,1)) == 0]

    def form(self,P):
        F, m = self.F, self.F.prod
        x,y,z = P
        return F.sum(m(y,y,z), F.neg[m(x,x,x)], F.neg[m(self.a,x,z,z)], F.neg[m(self.b,z,z,z)])

    def gradient(self,P):
        F, m, p = self.F, self.F.prod, self.F.p
        x,y,z = P
        return (F.neg[F.sum(m(3%p,x,x),m(self.a,z,z))],
                m(2%p,y,z),
                F.sum(m(y,y),F.neg[m(2%p,self.a,x,z)],F.neg[m(3%p,self.b,z,z)]))

    def tangent(self,P):
        return self.F.normalize(self.gradient(P))

    def add(self,P,Q):
        F, m = self.F, self.F.prod
        if P==O or Q==O:
            return Q if P==O else P
        x,y,_ = P
        u,v,_ = Q
        if x==u and F.sum(y,v)==0:
            return O
        if x==u:
            slope = m(F.sum(m(3,x,x),self.a),F.inv[m(2,y)])
        else:
            slope = m(F.sum(v,F.neg[y]),F.inv[F.sum(u,F.neg[x])])
        w = F.sum(m(slope,slope),F.neg[x],F.neg[u])
        return w, F.sum(m(slope,F.sum(x,F.neg[w])),F.neg[y]), 1


def fixtures():
    for p,extension in ((5,False),(7,False),(11,False),(13,False),(5,True)):
        F = Field(p,extension)
        candidates = product(F.elements,repeat=2) if not extension else [(1,1),(5,1),(1,5),(5,7),(0,1)]
        for a,b in candidates:
            if F.sum(F.prod(4%p,a,a,a),F.prod(27%p,b,b)):
                yield Cubic(F,a,b)
