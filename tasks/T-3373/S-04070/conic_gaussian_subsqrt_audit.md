# Scalar Gaussian limit throughout the dilute growing-mean window

Let \(N=q+1\) be the number of rational points of a nonsingular conic, and choose a uniform \(n\)-set. Write \(K_h\) for the number of chords supplied by the projective involution \(h\) in the set. Define \(W_i=\sum_h\binom{K_h}{i}\), \(X_i=\sum_h[K_h\geq i]\), and \(\mu_i=\mathbb E W_i\). Put \(p=n/N\) and \(\rho=n^2/q\).

For fixed \(t\geq3\), when \(q^{(t-2)/(2t)}=o(n)\) and \(n=o(\sqrt q)\),

\[
 \frac{W_t-\mu_t}{\sqrt{\mu_t}}\Longrightarrow N(0,1),
 \qquad
 \frac{X_t-\mathbb E X_t}{\sqrt{\mu_t}}\Longrightarrow N(0,1).
\]

There is no required power gap below \(\sqrt q\). The key upper bound, valid for fixed \(t\) once \(\rho\leq1/4\), is

\[
 \big\|(W_t-X_t)-\mathbb E(W_t-X_t)\big\|_2
 \leq C_t q\rho^{(t+1)/2}.
\]

When also \(n\to\infty\), the variance of this difference is asymptotic to \(t^2\mu_{t+1}\) and its mean is asymptotic to \(t\mu_{t+1}\).

## Uniform variance at every index used in inversion

Let \(k=2i\), where \(i\leq\lfloor n/2\rfloor\) need not be fixed. Denote the number of \(i\)-witnesses by \(M_i\), and their codegree at \(A\) by \(D(A)\). Write \(\Delta_{i,j}=\max_{|A|=j}D(A)\) and \(\bar D_j\) for the mean over \(j\)-sets.

Fix \(A\) with \(j\geq4\). For any contributing center, let \(b\) count its chords with both endpoints in \(A\). Its pairing forces exactly \(j-b\) chords, namely the \(b\) internal chords and the chords of the other \(j-2b\) vertices. When this is feasible, the remaining choices are at most \(q^{i-j+b}\). The following counts on candidate centers are uniform in \(i,j\).

- If \(b=0\), there are at most \(q^2\) centers.
- If \(b=1\), choose the one internal chord in at most \(\binom j2\) ways. Its line has at most \(q+1\leq2q\) candidate centers.
- If \(b\geq2\), two disjoint internal chords determine the center. There are at most \(3\binom j4\) choices of these two chords. Here \(j-b\geq\lceil j/2\rceil\).

Since \(j-\lceil j/2\rceil\geq2\), the exponent \(i+2-j\) in the first two cases is at most \(i-\lceil j/2\rceil\). Consequently

\[
 \Delta_{i,j}
 \leq\bigl(1+2\binom j2+3\binom j4\bigr) q^{i-\lceil j/2\rceil}
 \leq C i^4 q^{i-\lceil j/2\rceil}.
\]

For \(a=\lceil j/2\rceil\),
\(q^{i-a}p^{2i-j}=(qp^2)^{i-a}p^{2a-j}\leq1\), since
\(i\ge a\), \(p\le1\), and \(qp^2\le\rho\). The total number of witnesses is at most \(q^2 q^i/i!\), using at most \(q^2\) centers and at most \(q\) chords per center.

The fixed-size variance identity is

\[
\operatorname{Var} W_i
=\sum_{j=0}^{k}
\frac{(n)_{2k-j}(N-n)_j}{(N)_{2k}}
\sum_{|A|=j}(D(A)-\bar D_j)^2.
\]

For completeness, subtract the constant average witness multiplicity from the weight of each \(k\)-set. The resulting weighted count is centered at every prescribed sample size. If two \(k\)-sets meet in \(b\) vertices, expand the inclusion probability of their union in the basis \(\binom b j\). The coefficient at \(j\) is the probability of including \(2k-j\) specified vertices and excluding \(j\) different specified vertices, by inclusion–exclusion. The coefficient is the falling-factorial ratio above. Summing each \(\binom b j\) over pairs of supports gives the square of the centered codegree. Sharp triple transitivity makes the terms \(j\leq3\) zero.

Here \(2k\leq2n\), and

\[
 (N)_{2k}/N^{2k}\geq 1-\sum_{a=0}^{2k-1}a/N\geq1-2\rho\geq\tfrac12.
\]

Thus the coefficient at \(j\) is at most \(2p^{2k-j}\). Also

\[
 \sum_{|A|=j}(D(A)-\bar D_j)^2
 \leq \Delta_{i,j}\sum_{|A|=j}D(A)
 =\Delta_{i,j}M_i\binom{k}{j}.
\]

These estimates yield the uniform bound

\[
 \operatorname{Var} W_i
 \leq 2 M_i p^k \sum_{j=4}^k \binom{k}{j}\Delta_{i,j}p^{k-j}
 \leq C q^2 \frac{\rho^i4^i i^4}{i!}.
\]

## Exact inversion and the centered remainder

Every center has at most \(\lfloor n/2\rfloor\) selected chords. The pointwise binomial identity at a center gives the exact finite expansion

\[
 X_t=\sum_{i=t}^{\lfloor n/2\rfloor}(-1)^{i-t}
       \binom{i-1}{t-1} W_i.
\]

Take the centered expansion and apply the triangle inequality in \(L^2\). The coefficients \(\binom{i-1}{t-1}\) grow polynomially in \(i\) at fixed \(t\), and
\(\sum_i 2^i i^{t+1}/\sqrt{i!}\) converges. Hence the centered sum beginning at any fixed index \(a\ge t+1\) has norm at most \(C_t q\rho^{a/2}\). The first-moment bound
\(M_i p^{2i}\leq q^2\rho^i/i!\) similarly bounds the absolute mean of this tail by \(C_t q^2\rho^a\). These bounds require no growing cutoff.

For each fixed \(i\) and \(n\to\infty\),
\(\mu_i\sim q^2\rho^i/(2^i i!)\). Taking \(a=t+1\) gives the asserted centered upper bound, which is \(O_t(\sqrt{\mu_t}\sqrt\rho)\). Keeping the first omitted term \(tW_{t+1}\) and starting the remaining tail at \(a=t+2\) gives
\(\mathbb E(W_t-X_t)=t\mu_{t+1}+O_t(q^2\rho^{t+2})\). The fixed-index variance asymptotic below gives
\(\operatorname{Var}(W_t-X_t)\sim t^2\mu_{t+1}\).

Centering \(X_t\) by its actual mean is necessary in the full interval. For example, with \(n\sim\sqrt q/\log q\), the shift \(t\mu_{t+1}/\sqrt{\mu_t}\) has order \(q/(\log q)^{t+2}\).

## Audit of the witness CLT in the wider window

With \(t\) fixed and \(k=2t\), the same candidate-center argument gives
\(D_j=O_t(q^{t+2-j})\) for \(1\le j\le5\). For \(j\ge6\) it gives
\(D_j=O_t(q^{t-\lceil j/2\rceil})\). In the Bernoulli model of parameter \(p\), put \(\widetilde\mu_t=M_t p^k\). Then

\[
 D_jp^{k-j}=O_t(\widetilde\mu_t/n^j)\quad (j\le5),
 \qquad
 D_jp^{k-j}=O_t(\rho^{(k-j)/2})\quad(j\ge6).
\]

In particular all \(j=4,\ldots,k-1\) tend to zero. At \(j=4,5\) this uses \(\widetilde\mu_t/n^4=O_t(\rho^{t-2})\). Subtracting the conditional mean given the Bernoulli sample size removes the degrees 0 through 3 by triple transitivity. Orthogonality makes all other proper degrees negligible in variance relative to \(\widetilde\mu_t\).

For the degree-\(k\) term, the squared multiplicities have sum \(M_t+o(M_t)\). Indeed two distinct witnesses on the same support must use different centers. Their union consists of full alternating cycles and possibly one shared edge. At least one cycle occurs, so the pair product has order at most \(t\). There are \(O_t(q^3)\) such pairs and at most \(\lfloor t/2\rfloor\) cycles of \(O(q)\) choices each. The resulting \(O_t(q^{3+\lfloor t/2\rfloor})\) duplicate pairs are \(o(M_t)\), since \(M_t\asymp_t q^{t+2}\). The constant uniform subtraction in degree \(k\) has relative variance \(O_t(M_t/\binom Nk)=o(1)\). The degree-\(k\) variance is therefore asymptotic to \(\widetilde\mu_t\).

In a connected cluster of \(s\ge3\) centered Bernoulli monomials, every vertex must appear at least twice to contribute a cumulant. Order the supports so each new one meets the preceding union. If \(h\) of those overlaps have size at most five and their size sum is \(J\), the normalized cumulant contribution is bounded by

\[
 O_{s,t}(\widetilde\mu_t^{\,a}n^{-J}),
 \qquad a=1+h-s/2,\qquad J\geq h,\quad J\geq ka .
\]

The bound comes from choosing the first support with weight \(O(\widetilde\mu_t)\), then using \(D_jp^{k-j}\) at an overlap of size \(j\). To see the second constraint on \(J\), the union has at most \(sk/2\) vertices, so the sum of all overlaps is at least \(sk/2\). The other \(s-1-h\) overlaps are each at most \(k\).

When \(a<0\), the cluster vanishes because \(\widetilde\mu_t\to\infty\). When \(a=0\), one has \(h\ge1\). When \(a>0\), it is bounded by \(O_{s,t}((\widetilde\mu_t/n^k)^a)=O_{s,t}(q^{(2-t)a})\), which tends to zero. Disconnected cumulants vanish by independence, and a singly appearing vertex gives a centered factor of mean zero in every partition term. For every other collection, the absolute value of each partition term is \(O_{s,t}(p^v)\) for \(v\) distinct vertices, since each nonzero centered Bernoulli moment of positive order is \(O_{s,t}(p)\). Thus the weighted cluster bound gives all the needed higher cumulants. The normalized witness law after sample-size subtraction has variance tending to one and converges by moments to the standard normal law.

The same fixed-index codegree calculation gives \(\operatorname{Var} W_t(S_n)\sim\mu_t\) even if \(\mu_t\) does not diverge. In the exact variance identity the ratio of the coefficient at \(j=k\) to \((n)_k/(N)_k\) is \((N-n)_k/(N-k)_k\to1\), while the proper degrees are negligible by the bounds above. For nested uniform sets \(S_n\subseteq S_m\) and centered counts \(Z_t(n),Z_t(m)\),

\[
 \mathbb E[Z_t(n)\mid S_m]=a_{n,m} Z_t(m), \qquad
 a_{n,m}=(n)_k/(m)_k.
\]

Therefore the squared difference has expectation
\(\operatorname{Var}W_t(S_n)+(1-2a_{n,m})\operatorname{Var}W_t(S_m)=o(\mu_t)\) when \(m/n\to1\). The estimate is uniform on any deterministic window \(m/n=1+o(1)\), by the uniform asymptotic bounds just established. Take a binomial sample size \(K\) independent of the nested sets. The probability of \(K\) outside such a window can be made \(o(1)\), and Chebyshev on the window transfers the Bernoulli conclusion to \(n\). This only uses a bound in probability for the rare distant sample sizes.

## Thresholds one and two

At fixed size \(W_1=(q-1)\binom n2\) and \(W_2=3\binom n4\) are deterministic. Their full inversions have first random terms \(+W_3\) and \(-2W_3\), and the centered remainders have norm \(O(q\rho^2)\).

- If \(q^{1/6}\ll n\ll\sqrt q\), the centered pair normalized by \(\sqrt{\mu_3}\) converges to \((Z,-2Z)\) for one standard normal \(Z\).
- If \(n\sim c q^{1/6}\) with \(c>0\), the centered pair converges without a growing scale to \((P-\lambda,-2(P-\lambda))\), where \(P\) is Poisson of mean \(\lambda=c^6/48\).
- If \(n\ll q^{1/6}\), then \(W_3=0\) with probability tending to one. On that event \(X_1=W_1-W_2\) and \(X_2=W_2\) exactly.
