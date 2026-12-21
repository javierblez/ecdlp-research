# Lower thresholds and the maximum in the Poisson window

Let \(r\ge3\) be fixed, \(N=q+1\), and choose a uniform \(n\)-set on the rational conic with \(n\sim c q^{1/2-1/r}\), \(c>0\). For each center \(h\) let \(K_h\) count its chords contained in this support. Set \(X_t=\#\{h:K_h\ge t\}\) and \(W_t=\sum_h\binom{K_h}{t}\). A witness counted by \(W_t\) consists of a labeled center and \(t\) of its disjoint chords. If \(p_k=(n)_k/(N)_k\), its mean is
\[
 \mu_t=\mathbb E W_t
 =p_{2t}\sum_h\binom{(N-f_h)/2}{t}
 \sim \frac{c^{2t}}{2^t t!}q^{\,2-2t/r}.
\]
Here \(f_h\le2\) is the number of rational fixed points. In characteristic two the nucleus has no chords and may be omitted. For fixed \(t\), \(\mathbb E X_t\sim\mu_t\), since \(0\le W_t-X_t\le (t+1)W_{t+1}\) and \(\mu_{t+1}/\mu_t=O(n^2/q)=o(1)\).

## Laws and covariances

* If \(t<r\), then \(X_t/\mu_t\to1\) in \(L^2\), jointly for all these finitely many thresholds. For \(t>r\), all the \(X_t\) vanish simultaneously with probability tending to one.
* If \(X_r\Rightarrow\mathrm{Poisson}(\lambda)\), \(\lambda=c^{2r}/(2^r r!)\), the maximum multiplicity \(H=\max_h K_h\) satisfies \(\Pr(H=r)\to1-e^{-\lambda}\), \(\Pr(H=r-1)\to e^{-\lambda}\). The number of centers with **exactly** \(r\) chords has the same limit as \(X_r\).
* For fixed \(3\le t\le s\), \(\operatorname{Cov}(W_t,W_s)\sim\binom{s}{t}\mu_s\), and \(\operatorname{Cov}(X_t,X_s)\sim\mu_s\). In particular \(\operatorname{Var}(X_t)\sim\mu_t\) for \(t\ge3\). Counts at distinct thresholds \(3\le t<s\) have vanishing limiting correlation.
* The first two witness counts are deterministic, \(W_1=(q-1)\binom n2,\ W_2=3\binom n4\). For \(s\ge3\),
\[
 \operatorname{Cov}(X_1,X_s)\sim\binom{s-1}2\mu_s,\qquad
 \operatorname{Cov}(X_2,X_s)\sim(1-\binom s2)\mu_s .
\]
 The leading covariance matrix of \((X_1,X_2)\) is \(\mu_3\left(\begin{smallmatrix}1&-2\\-2&4\end{smallmatrix}\right)\), entry by entry. When \(r=3\), \((X_1-W_1+W_2,X_2-W_2)\Rightarrow(Z,-2Z)\) for \(Z\sim\mathrm{Poisson}(\lambda)\).

## The finite-population cancellation

For two weighted witness families on \(k\) and \(\ell\) vertices, let \(d_k(A)\) and \(d_\ell(A)\) be the total weights containing \(A\). Write \(\bar d_{k,j}\) for the mean over \(j\)-subsets. For \(N\ge k+\ell\), expanding in the overlap size gives exactly
\[
 \operatorname{Cov}(W_{k/2},W_{\ell/2})
 =\sum_{j=0}^{\min(k,\ell)}
 \frac{(n)_{k+\ell-j}(N-n)_j}{(N)_{k+\ell}}
 \sum_{|A|=j}(d_k(A)-\bar d_{k,j})(d_\ell(A)-\bar d_{\ell,j}).
\]
Indeed a pair of witnesses intersecting in \(i\) vertices occurs with probability \(p_{k+\ell-i}\). Expand this function of \(i\) in the basis \(\binom ij\). Its \(j\)-th forward difference at zero is the probability that \(k+\ell-j\) named vertices are present and \(j\) other named vertices are absent, by inclusion–exclusion. Replacing each family by the uniform complete family of the same total weight gives the product of means. Subtracting these equality cases gives the identity. The projective group is triply transitive on its rational parameter line, and both witness families are invariant under it. Thus the terms at \(j=0,1,2,3\) vanish individually.

Consider threshold witnesses of sizes \(2t,2s\), \(3\le t\le s\). In the remaining terms, all pairs with shared vertices contribute only if their full overlap size \(i\ge4\). For each pair, the sum of coefficients times \(\binom ij\) for \(4\le j\le i\) is \(O_{s,t}(p_{2t+2s-i})\), and equals \(p_{2t+2s-i}(1+o(1))\) for \(i\ge4\). The leading part is \(j=i\), since \(n/N\to0\). The subtracted uniform mean-codegree terms together are \(O_{s,t}(\mu_t\mu_s/n^4)=o(\mu_s)\), using \(\mu_t/n^4=O(q^{(4-2t)/r})\).

For two different centers, let \(d\) be their product order. A pair of certificates with overlap \(i\) has \(t+s-i\) ordinary path components, along with \(h\) full alternating \(2d\)-cycles and possibly one common double edge. This follows by counting edges and vertices on each component, counting the common edge twice. Every path and full cycle has \(O_{s,t}(q)\) placements; the double edge has at most one. For each bounded admissible order there are \(O_{s,t}(q^3)\) pairs of centers, while in total there are \(O(q^4)\). A full cycle forces \(d\le t\). Thus the ratio of this contribution to \(\mu_t\mu_s\) is at most \(O(n^{-i})\) when \(h=0\), and \(O(q^{h-1}/n^i)\) when \(h\ge1\). In the latter case \(i\ge4h,\ h\le\lfloor t/2\rfloor\). For \(r\ge4\), \(q/n^4=O(1)\), and \(i\ge4\) makes the contribution \(O(\mu_t\mu_s/n^4)=o(\mu_s)\). For \(r=3\) its ratio to \(\mu_s\), when \(h\ge1\), is \(O(q^{1-2t/3+h/3})=O(q^{1-t/2})=o(1)\).

At the same center, intersecting certificates have \(l\) common edges and exactly \(2l\) shared vertices. For each \(s\)-witness there are precisely \(\binom{s}{t}\) nested \(t\)-witnesses. Their contribution is \((1+o(1))\binom{s}{t}\mu_s\). For \(l<t\), there are \(O(q^{t-l})\) choices per \(s\)-witness, requiring \(2(t-l)\) extra vertices. Their total is \(O(\mu_s(n^2/q)^{t-l})=o(\mu_s)\). This proves the covariance formula for \(W\), including the diagonal.

## Passing from witnesses to centers

For fixed \(L\ge t\), binomial inversion on every center gives
\[
 X_t=\sum_{i=t}^{L}(-1)^{i-t}\binom{i-1}{t-1}W_i+R_{t,L},
 \qquad |R_{t,L}|\le C_{t,L}W_{L+1}.
\]
When \(K_h\le L\) the inversion is exact. When \(K_h>L\) the pointwise absolute error is a bounded linear combination of binomial coefficients of degrees at most \(L\), plus at most one, and is bounded by \(C_{t,L}\binom{K_h}{L+1}\). Take \(L>r,\ L>2s-t\). The preceding witness variance and \(\mu_{L+1}=o(1)\) give \(\|W_{L+1}\|_2=O(\sqrt{\mu_{L+1}})\). Any covariance involving this remainder is \(o(\mu_s)\) by Cauchy–Schwarz and these choices of \(L\).

In the finite covariance sum only terms with larger index \(s\) survive at order \(\mu_s\). For \(3\le t\le s\) their coefficient is \(\sum_{i=t}^s(-1)^{i-t}\binom{i-1}{t-1}\binom{s}{i}=1\). At \(t=1,2\), the first two witness counts are deterministic because each chord belongs to \(q-1\) centers and each perfect pairing on four points gives exactly one center. Removing their summands gives the stated coefficients for \(s\ge3\). If both thresholds are at most two, the first random terms are \(+W_3,-2W_3\); all terms of higher index have smaller standard deviation. The variance and mean estimates prove the lower-threshold \(L^2\) law, and \(\Pr(X_{r+1}>0)\le\mu_{r+1}=o(1)\) proves simultaneous disappearance above the critical threshold. The law of the maximum follows by intersecting the lower- and upper-threshold events with \(X_r=0\).

## Marked critical points and a partial central limit theorem

In the Bernoulli sample of density \(p=n/N\), index each witness by its center and its full unordered list of \(r\) chords. Disjoint witnesses are independent; take overlapping witnesses as dependency neighborhoods. For distinct centers the preceding overlap bound with \(i\ge1\) gives a total joint probability \(o(1)\) at \(t=s=r\), since \(\mu_r=O(1)\). Distinct witnesses at the same center with at least one common edge contribute \(O(\mu_r n^2/q)=o(1)\). The Stein–Chen bound for a process of locally dependent indicators now gives an \(o(1)\) total-variation distance from independent Poisson atoms of mean \(p^{2r}\) per witness. The sum of products of means over overlapping pairs is bounded by their joint-probability sum; the added diagonal contributes \(\mu_r p^{2r}(1+o(1))\).

For fixed sample size, couple a Bernoulli sample of random size \(B\sim\mathrm{Binomial}(N,p)\) and the uniform \(n\)-sample as initial segments of one uniform random ordering. The expected number of changed \(t\)-witnesses is \(O_t(\mu_t/\sqrt n)\). In fact their expected count at deterministic size \(b\) is proportional to \((b)_{2t}\), and \(\mathbb E|(B)_{2t}-(n)_{2t}|=O_t(n^{2t-1/2})\) by the polynomial difference inequality and binomial moments. Thus the full critical process carries over in total variation. Projection to centers gives independent Poisson counts with rates \(\binom{(N-f_h)/2}{r}p^{2r}\). With probability \(1-o(1)\) every qualifying center supplies a unique witness, since \(X_{r+1}=0\). Any mark assigned deterministically to witnesses or centers can be retained; counts in disjoint mark classes converge to independent Poisson variables whenever the class intensities converge. In odd characteristic the two fixed-point types each have limiting rate \(\lambda/2\). Conditional on a fixed positive number of critical witnesses, their centers have the asymptotically uniform law on the center set, and their chord lists are uniform conditional on each center.

A one-dimensional normal limit also follows for \(3\le t<r\) with \(4t>3r+2\), equivalently \(\mu_t=o(n)\). In the Bernoulli sample the scalar Stein–Chen bound includes a factor \(\min(1,1/\mathbb E W_t)\). Its overlapping-pair error after that factor is \(O(\mu_t/n+n^2/q)=o(1)\). Thus \(W_t\), centered at its mean and divided by \(\sqrt{\mu_t}\), converges to a standard normal. The coupling changes it by \(o_{L^1}(\sqrt{\mu_t})\), and the centered difference \(X_t-W_t\) is \(o_{L^2}(\sqrt{\mu_t})\) by the finite inversion. This provides a marginal CLT for \(t=r-1\) whenever \(r\ge7\).

**Finite check.** Running **python work/conic_critical_window_lower.py** compares the exact codegree identity and the two deterministic witness identities against direct projective-plane enumeration. All 44 covariance comparisons pass over \(\mathbf F_{11},\mathbf F_{13},\mathbf F_{16}\).
