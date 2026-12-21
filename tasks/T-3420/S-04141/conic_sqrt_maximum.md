# Maximum chord multiplicity at square-root support size

Let \(n\sim c\sqrt q\), with \(c>0\), and choose a uniform \(n\)-set on the rational points of a nonsingular conic over \(\mathbf F_q\). For each nonidentity projective involution \(h\) let \(K_h\) count its chord pairs in the sample. Set \(H=\max_h K_h\), \(X_r=\#\{h:K_h\geq r\}\), and
\[
 N=q+1,\qquad p=n/N,\qquad \lambda_q=qp^2/2,\qquad
 A_q(r)=e^{-\lambda_q}q^2\lambda_q^r/r!.
\]
Here and below logarithms are natural. For \(r=r(q)\to\infty\) with \(r=O(\log q/\log\log q)\), the sharp distribution formula is
\[
 \Pr(H<r)=e^{-A_q(r)}+o(1).
\]
In particular \(H/(2\log q/\log\log q)\to1\) in probability.

There is also concentration on two adjacent integers. For large \(q\), let
\[
 R_q=\max\{r\in\mathbb N:r\geq1,\ A_q(r)\geq r^{-1/2}\}.
\]
Then \(\Pr(H\in\{R_q-1,R_q\})\to1\), and
\[
 \Pr(H=R_q-1)=e^{-A_q(R_q)}+o(1),\qquad
 \Pr(H=R_q)=1-e^{-A_q(R_q)}+o(1).
\]
The parameter \(\lambda_q\), rather than just its limit \(c^2/2\), occurs inside the \(r\)-th power.

## Uniform distinct-center witness moment

There are \(q^2+O(1)\) nonidentity involutions, each with \(L_h=q/2+O(1)\) chord pairs. Two distinct involutions share at most one chord: two such chords would have disjoint endpoints and determine their common off-conic center, hence the same involution.

Fix \(k\) distinct centers \(h_1,\ldots,h_k\), with \(k\) independent of \(q\). Let \(a_i=r+b_i\), where all \(b_i\) are nonnegative and bounded independently of \(q\). Choose \(a_i\) chords uniformly from center \(h_i\), independently between centers. If \(V\) is the union size of their endpoints, and \(m_x\) counts the selected chords incident to label \(x\), then
\[
 D=2\sum_i a_i-V=\sum_x(m_x-1)_+ .
\]
We prove \(\mathbb E p^{-D}=1+o(1)\), uniformly over the choices of centers and bounded offsets.

For a fixed label, expand
\[
 p^{-(\ell-1)_+}=\sum_{j=0}^{\ell}\binom{\ell}{j}c_j,\qquad
 c_j=p(p^{-1}-1)^j+(1-p)(-1)^j.
\]
This follows by the binomial theorem, with \(\ell=0\) read separately or with \(0^0=1\). The coefficients satisfy \(c_0=1\), \(c_1=0\), and \(0\le c_j\le2p^{1-j}\) for \(j\ge2\) once \(p\le1/2\).

View each color-labeled chord as a variable. The expansion over all labels chooses at each label either nothing or a single subset of at least two of the incident chord variables. Regard each such chosen subset as a hyperedge. All variables in the chosen hyperedges must belong to their respective random chord lists. The probability of containing \(u_i\) specified variables of color \(i\) is at most \((a_i/L_{h_i})^{u_i}\). Set \(\eta=\max_i a_i/L_{h_i}=O(r/q)\).

For a connected component of a nonempty hyperedge selection, let \(m\) be its number of chord variables and \(v\) the number of distinct rational endpoints of those variables, including endpoints at which no hyperedge was selected. If there are \(\ell\) selected hyperedges and \(T\) incidences in them, then \(\ell\le m\) and \(T-\ell\le 2m-v\). The latter inequality follows label by label: a chosen subset of size \(j\) uses \(j-1\) units of collision, while all variables incident to the label have at least \(j-1\) such units. Thus the component activity is bounded by
\[
 2^\ell\eta^m p^{-(T-\ell)}
 \le (C r)^m q^{-v/2}.
\]
The constant may depend on \(c,k\), and the bound on the offsets. Every rational label is in at most one chord of each color, so \(v\ge2m/k\).

The simple adjacency graph on the chord variables, with a link for sharing an endpoint, has \(O_k(q)\) vertices and maximum degree at most \(2(k-1)\). A connected \(m\)-set is the set of vertices in a length \(2m-2\) walk along one of its spanning trees, so there are at most \(O_k(q) C_k^m\) such sets. On these variables the choices of label subsets add only another \(C_k^m\) factor, since there are at most \(2m\) endpoints and \(2^k\) options at each. The case \(v=2\) has only \(O_k(1)\) locations: all variables have the same physical chord, and each color pair can identify at most one such chord. Its total activity is \(O_{k,c}(r^k/q)\). For \(v\ge3\) and \(m\le2k\), the total activity is \(O_{k,c}(r^{2k}/\sqrt q)\). For \(m>2k\), use \(v\ge2m/k\) and sum the geometric bound
\[
 O_k(q)\sum_{m>2k}(C_k r q^{-1/k})^m=o(1).
\]
For \(k=1\) there are no hyperedges at all. In all cases the sum of activities of possible nonempty connected components is \(o(1)\). Dropping compatibility restrictions between components bounds the full expansion by the product of \(1+\text{activity}\) over individual components, and hence by the exponential of their activity sum. This proves the claimed \(1+o(1)\) bound.

For \(V\le 2k(r+\max b_i)\), the exact uniform-sample inclusion probability satisfies
\[
 (n)_V/(N)_V=p^V(1+O_k(r^2/n)).
\]
This follows by bounding the product of falling-factorial correction factors. Therefore the uniform mixed witness moment is
\[
 \mathbb E\prod_{i=1}^k\binom{K_{h_i}}{r+b_i}
 = (1+o(1))\prod_{i=1}^k \binom{L_{h_i}}{r+b_i}p^{2(r+b_i)}.
 \tag{1}
\]

## From witnesses to high-center probabilities

For prescribed distinct centers put \(B=\prod_i\binom{L_{h_i}}r p^{2r}\). To count the event that all have exactly \(r\) chords, sum over all selected \(r\)-witness tuples. For each such tuple, the total number of unmarked selected chords of these colors is \(T=\sum_i(K_{h_i}-r)\). On the event \(T=0\) there is exactly one witness tuple. The Bonferroni bounds for \([T=0]\) thus give lower and upper bounds on the exact event, whose term of index \(\ell\) is
\[
 \sum_{\substack{b_1+\cdots+b_k=\ell\\b_i\ge0}}
   \left(\prod_i\binom{r+b_i}{r}\right)
   \mathbb E\prod_i\binom{K_{h_i}}{r+b_i}.
\]
The identity \(\binom Kr\binom{K-r}{b}=\binom{r+b}r\binom K{r+b}\) gives these terms. For each fixed \(\ell\), equation (1) shows that the term divided by \(B\) tends uniformly to \((k c^2/2)^\ell/\ell!\): the precise individual ratio after cancellation is \(\binom{L_{h_i}-r}{b_i}p^{2b_i}\). Applying odd and even truncations and then increasing the truncation yields
\[
 \Pr(K_{h_i}=r\ \text{for all }i)=(e^{-k\lambda_q}+o(1))B.
\]
The probability that all \(K_{h_i}\ge r\) and at least one is above \(r\) is at most the sum of mixed witness moments with one width \(r+1\) and the others \(r\). By (1) each ratio to \(B\) is \(O((L_{h_i}-r)p^2/(r+1))=O(1/r)\). This proves the same asymptotic for the joint exceedance probability.

The factor \(e^{-k\lambda_q}\) is essential here. Although the probability of centers above a level of bounded expected count tends to zero, their extra choices of \(r\)-witnesses can still contribute to witness moments.

## Factorial moments and the integer threshold

Uniformly among the centers,
\(\binom{L_h}r p^{2r}=(1+o(1))\lambda_q^r/r!\).
Summing the preceding probabilities over ordered distinct centers gives, for each fixed \(k\ge1\),
\[
 \mathbb E(X_r)_k=(1+o(1))A_q(r)^k.
\]
If \(A_q(r)\to0\), Markov's inequality gives \(\Pr(X_r=0)\to1\). If it tends to infinity, the first two factorial moments give \(\operatorname{Var}(X_r)/(\mathbb E X_r)^2\to0\). If it tends to a finite positive value, Bonferroni bounds on \(\Pr(X_r=0)\) give the Poisson zero probability, and the factorial moments give the Poisson law for \(X_r\). Subsequencing over the extended nonnegative range yields \(\Pr(H<r)=e^{-A_q(r)}+o(1)\) on every sequence in the stated range.

At \(r=(2\pm\epsilon)\log q/\log\log q+O(1)\), Stirling's formula gives \(\log A_q(r)=\mp\epsilon\log q+o(\log q)\), which proves the first-order maximum. For the two-integer conclusion, \(R_q\sim2\log q/\log\log q\) by the same estimate, using the eventual decrease of \(A_q(r)\sqrt r\). Then \(A_q(R_q-1)\ge\sqrt{R_q}/\lambda_q\to\infty\) and \(A_q(R_q+1)<(R_q+1)^{-1/2}\to0\). The sharp law at \(R_q\) finishes the calculation.

For a continuous estimate of the threshold location, let \(x_q\) solve \(x_q\log(x_q/(e\lambda_q))=2\log q\) in the increasing range. Stirling's formula in \(A_q(r)\sqrt r\) gives \(R_q=x_q+O(1)\). Equivalently
\[
 x_q=\frac{2\log q}{W(2\log q/(e\lambda_q))},
\]
where \(W\) is the positive inverse of \(w\mapsto we^w\). The exact factorial threshold \(R_q\) gives the lattice probabilities above.
