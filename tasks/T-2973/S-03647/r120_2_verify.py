#!/usr/bin/env python3
def velu_3(P, b, p):
    if P is None or P[0] == 0: return None
    x, y = P
    X = ((pow(x, 3, p) + 4 * b) * pow(x * x % p, p - 2, p)) % p
    Y = (y * (pow(x, 3, p) - 8 * b) * pow(pow(x, 3, p), p - 2, p)) % p
    return (X, Y)

def main():
    p, b = 2053, 1
    w = None
    for g in range(2, p):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1 and pow(cand, 3, p) == 1:
            w = cand; break
    assert w is not None
    checked = 0
    for x in range(1, p):
        rhs = (x**3 + b) % p
        if pow(rhs, (p-1)//2, p) == 1:
            q, s = p-1, 0
            while q%2==0: q//=2; s+=1
            z = 2
            while pow(z,(p-1)//2,p)!=p-1: z+=1
            c=pow(z,q,p); t=pow(rhs,q,p); m=s; y=pow(rhs,(q+1)//2,p)
            while t!=1:
                i=1; tmp=(t*t)%p
                while tmp!=1: tmp=(tmp*tmp)%p; i+=1
                bt=pow(c,1<<(m-i-1),p); m=i; c=(bt*bt)%p; t=(t*c)%p; y=(y*bt)%p
            P = (x, y)
            wP = ((w * x) % p, y)
            phi_P = velu_3(P, b, p)
            phi_wP = velu_3(wP, b, p)
            assert phi_wP == ((w * phi_P[0]) % p, phi_P[1])
            checked += 1
            if checked >= 200: break
    print(f"PASS: R120.2 verified Velu 3-isogeny CM commutation phi([w]P) = [w]phi(P) (w={w}) on {checked}/200 points mod p={p}")

if __name__ == "__main__":
    main()
