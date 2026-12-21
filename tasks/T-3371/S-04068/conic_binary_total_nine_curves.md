# Binary divisors with nine centers

Every binary divisor with total \(X=9\) has profile \((1,1,1,1,1,1,3)\). The 40 equations are absolutely irreducible and have geometric genus zero. The affine counts below are for the equations themselves. Removing intersections with the other determinant curves or the forbidden curves changes each count by a bounded amount.

Put \(q=2^m\) and \(\epsilon=(-1)^m\). The multiplicities of the four affine count types are

| Chart | \(q\) | \(q-1\) | \(q-\epsilon\) | \(q-1-\epsilon\) | Sum |
|---|---:|---:|---:|---:|---|
| Same deletion, cycle | 3 | 3 | 0 | 0 | \(6q-3\) |
| Different deletions, shared edge | 0 | 2 | 0 | 2 | \(4q-4-2\epsilon\) |
| Different deletions, four-cycle | 8 | 4 | 4 | 12 | \(28q-16-16\epsilon\) |
| Different deletions, long path | 1 | 0 | 1 | 0 | \(2q-\epsilon\) |

With the chart weights \(1/12,1/4,1/8,1/2\), the sum before removing intersections is \(6q-13/4-3\epsilon\). Dividing the weighted two-center incidence count by \(\binom 92\) and applying the projective group factor gives leading raw count \(q(q^2-1)q/6\). Thus the probability at total nine is \(840q^{-3}+O(q^{-4})\). These divisors contribute no Frobenius trace of size \(q^{1/2}\).

## Birational models

There are 24 equations linear in one variable. For a graph equation \(A(t)u+C(t)=0\), the parameter \(t\) gives one point at each value with \(A(t)\ne0\). There is no affine point at \(A(t)=0\), since \(A,C\) are coprime. The three inseparable quadratic equations \(A(t)u^2+C(t)=0\) have exactly the same count rule because a finite binary field is perfect. For the birational assertion, write \(t=s^2\) and \(u=C(s)/A(s)\). Irreducibility shows that \(u\) does not belong to \(\mathbb F_2(t)\), so the function field is the degree-two purely inseparable field \(\mathbb F_2(s)\).

For the remaining equations \(A(t)u^2+B(t)u+C(t)=0\), put \(y=A(t)u/B(t)\). This yields \(y^2+y=A(t)C(t)/B(t)^2\). The table gives \(v\) such that replacing \(y\) by \(y+v\) gives the displayed right-hand side. Here \(t=b\). Indices refer to the zero-based positions in the corresponding chart's `curves` list in `conic_binary_divisors.json`.

| Chart and divisor index | Shift \(v\) | Reduced right-hand side |
|---|---|---|
| Four-cycle 7 | \(0\) | \(1+1/t\) |
| Four-cycle 10 | \(1/(t+1)\) | \(1/t\) |
| Four-cycle 12 | \(0\) | \(t+1\) |
| Four-cycle 15, long path 19 | \(1/(t+1)\) | \(1+1/(t+1)\) |
| Four-cycle 16, 22 | \(1/(t+1)\) | \(t\) |
| Four-cycle 17 | \(1/(t+1)\) | \(1/(t+1)\) |
| Four-cycle 18 | \(t/(t+1)^2\) | \(1/(t+1)\) |
| Four-cycle 19 | \(0\) | \(t+1\) |
| Four-cycle 23 | \(t/(t+1)^2\) | \(1+1/(t+1)\) |
| Four-cycle 24 | \(1/(t+1)\) | \(1/t\) |
| Four-cycle 25 | \(0\) | \(1+1/t\) |

Each reduced equation solves for \(t\) as a rational function of the shifted \(y\). This exhibits a rational parameter over \(\mathbb F_2\). Each right-hand side has a simple pole, so it cannot be of the form \(w^2+w\) even over the algebraic closure. At a parameter with \(A B\ne0\), its number of affine solutions is \(1+(-1)^{\operatorname{Tr}(f(t))}\), where \(f(t)\) is the reduced right-hand side. At roots of \(A B\) the original equation has exactly one solution, via its linear or square term. For \(f=t+e\) the additive-character sum over the full field is zero. For \(f=1/(t-d)+e\), its sum over the parameters other than the pole is \(-(-1)^{em}\). Excluding any further roots of \(A B\) leaves precisely the offsets in the first table.

The verifier checks all the rational-function identities, gives the count for each input curve, and independently enumerates every affine point over \(q=2,4,8,16,32,64,128\).

```sh
python work/conic_binary_total_nine_curves.py
```
