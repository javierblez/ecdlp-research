# Finite checks for the conic Poisson limit

The oracle builds every secant by direct plane incidence. A witness is a center and an unordered \(r\)-subset of its secants. The code checks uniqueness of each chord matching and records multiplicity when different centers have witnesses on the same support. For example, at \(q=8,r=3\) there are 252 witnesses on 84 supports, with exactly three witnesses at each support.

The verification uses 17 field-threshold pairs with \(q=5,7,8,9,11,13,16\) and \(r=3,4,5\) whenever the full conic contains \(2r\) points. It checks every subset codegree in those cases. The probability and factorial-moment checks use every draw size \(0\le n\le q+1\), giving 216 triples \((q,r,n)\).

## Codegrees

For \(B\) of size \(j\), a center with \(L\) secants can contribute only if every point of \(B\) is paired. If \(b\) of its secants have both endpoints in \(B\), then \(j-b\) secants are forced and the exact codegree contribution is
\[
\binom{L-j+b}{r-j+b}.
\]
There are at most \(q^2\) centers when \(b=0\), at most \(\binom j2(q-1)\) when \(b=1\), and at most \(3\binom j4\) when \(b\ge2\). For the last bound, two disjoint chords determine the center. With \(K=\lfloor(q+1)/2\rfloor\), the verified upper bound for the total codegree is
\[
q^2\binom{K-j}{r-j}
+\binom j2(q-1)\binom{K-j+1}{r-j+1}
+3\binom j4\binom{K-\lceil j/2\rceil}{r-\lceil j/2\rceil}.
\]
It gives \(\Delta_j=O_r(q^{\max(r+2-j,r-\lceil j/2\rceil)})\). When \(1\le j<2r\), multiplying \(\#W\Delta_j\) by the inclusion bound for \(4r-j\) distinct labels gives exponent at most \(-\min(\beta,2/r)\). The two terms in the maximum yield \(-\beta j\) and \(-2+j/r-\mathbf1_{j\text{ odd}}/2\), respectively.

## Exact overlap counts

Let \(H_j\) be the number of unordered pairs of distinct witnesses whose supports intersect in \(j\) labels, and let \(\lambda(B)\) be the codegree. The program recovers \(H_j\) by triangular inversion of
\[
\sum_{|B|=j}\binom{\lambda(B)}2
=\sum_{t\ge j}\binom tj H_t .
\]
For \(q\le9\) it also checks every overlap bin by direct witness-pair enumeration. The same-center portion is computed directly in all cases. For intersection size \(2a\) it agrees with
\[
\frac12\sum_C\binom{L_C}{r}\binom ra\binom{L_C-r}{r-a},
\qquad 0\le a<r.
\]

Pairs on the same support have different centers, and their product has order \(2\le d\le r\). The oracle verifies this from the actual partner permutations. It also checks the count of such supports at each marked center pair by selecting full alternating \(2d\)-cycles and, when available, the shared chord. At \(q=16,r=4\), the 14,790 equal-support pairs split into 10,710 of order two and 4,080 of order three.

## Uniform-size inclusion and coupling

The inclusion probability of a fixed \(t\)-set is checked both as \(\binom{q+1-t}{n-t}/\binom{q+1}{n}\) and as a falling-factorial ratio. The verifier checks the unconditional and conditional upper bounds by powers of \(n/(q+1)\). It independently enumerates every \(n\)-set and compares its first witness moment with the inclusion formula and its second factorial moment with \(2\sum_j H_j p_{4r-j}\). It also checks the upper bound on the event that the witness count differs from the center count, using the expected number of \((r+1)\)-chord witnesses.

For the uniform coupling when \(n\ge8r\), the additional checks use the exact binomial coefficient for preserving a disjoint witness when missing labels of the conditioned witness are inserted. They verify the destruction bound \((2r)^2/(n-2r)\). In the same range the product of two marginal inclusion probabilities is at most \((3/2)^{2r}\) times even the disjoint joint probability, hence at most that constant times the joint probability of any pair of witnesses.

```sh
python work/conic_poisson_oracle.py
```
