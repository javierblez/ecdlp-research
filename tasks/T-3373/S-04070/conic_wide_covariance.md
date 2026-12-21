# Covariances throughout the sparse conic regime

Let \(N=q+1\), \(S\) be a uniform \(n\)-set, \(p=n/N\), and \(\alpha=Np^2=n^2/N\). Write \(W_i=\sum_h\binom{K_h}{i}\), \(X_i=\sum_h1_{K_h\ge i}\), and \(\mu_i=\mathbb E W_i\). All statements below use the **exact** mean \(\mu_i=(n)_{2i}M_i/(N)_{2i}\), where \(M_i\) is the witness count before sampling. The bounds hold uniformly when \(2s\le n\), \(\alpha\le1\), and \(q\) is sufficiently large in terms of \(s\).

For \(3\le t\le s\),
\[
 \operatorname{Cov}(W_t,W_s)=\binom{s}{t}\mu_s+O_{t,s}(\alpha\mu_s),
 \qquad
 \operatorname{Cov}(X_t,X_s)=\mu_s+O_{t,s}(\alpha\mu_s).
\]
If \(s\ge3\), the respective coefficients in \(\operatorname{Cov}(X_1,X_s)\) and \(\operatorname{Cov}(X_2,X_s)\) are \(\binom{s-1}{2}\) and \(1-\binom s2\), with the same error. For \((X_1,X_2)\) alone, \(n\ge6\), the covariance matrix is \(\mu_3\left(\begin{smallmatrix}1&-2\\-2&4\end{smallmatrix}\right)+O(\alpha\mu_3)\) entrywise. In particular these are asymptotic equivalents whenever \(n=o(\sqrt q)\). No fixed power gap below \(\sqrt q\) is needed; the relative estimates even allow fixed \(n\ge2s\). When also \(n\to\infty\), \(\mu_s=(1+O_s(1/n+1/q))N^2\alpha^s/(2^ss!)\).

## Uniform bound for all witness orders

For any \(1\le i\le j\le n/2\),
\[
 \left|\operatorname{Cov}(W_i,W_j)\right|
 \le C N^2 j^4\,\frac{(2\alpha)^j}{j!},
\]
with an absolute constant. If \(i\le2\) the covariance vanishes exactly. This bound allows the complete binomial inversion at arbitrarily slowly decreasing \(\alpha\).

Let \(D_{i,l}\) be the largest weighted codegree of an \(l\)-set for \(i\)-witnesses. For every \(4\le l\le2i\),
\[
 D_{i,l}p^{2i-l}\le C l^4.
\]
For a fixed \(l\)-set and a possible center let \(b\) count the complete chords of its involution among these labels. Given this center the \(l-2b\) other partners are forced; choosing \(u=i-l+b\ge0\) additional chords completes the witness in at most \(N^u/u!\) ways (and zero ways if a prescribed point is an involution fixed point). In the three cases \(b=0, b=1, b\ge2\), the respective bounds on candidate centers are \(N^2,l^2N,l^4\). Two disjoint prescribed chords determine a unique common center, so the last bound sums **all** \(b\ge2\) together. The number \(b\) is fixed once the center is given. Multiplication by \(p^{2i-l}\) supplies \(\alpha^u p^{l-2b}\). At \(b=0,1\), \(N^{2-b}p^{l-2b}\le1\) because \(p\le N^{-1/2}\) and \(l\ge4\). This proves the claimed bound.

In the exact bilinear codegree identity from **conic_critical_window_lower.md**, the sum begins at \(l=4\) by triple transitivity. The absolute value of the centered inner product at degree \(l\) is bounded by \(D_{i,l} M_j\binom{2j}{l}\), because this bounds both the positive uncentered cross term and the positive mean-product term. The scalar inclusion–exclusion coefficient is at most \(p^{2i+2j-l}\). Finally \(M_j p^{2j}\le N^2(\alpha/2)^j/j!\), and \(\sum_l\binom{2j}{l}l^4\le(2j)^4 4^j\). Combining these bounds proves the uniform mixed estimate. The exact coefficient formula applies since \(2i+2j\le2n\le N\) for all sufficiently large \(N\) under \(\alpha\le1\).

## The leading term for fixed orders

Write \(i,s\) for fixed witness thresholds with \(3\le i\le s\). For two fixed witnesses intersecting in \(l\ge4\) vertices, the total \(j\ge4\) codegree weight is at most their simultaneous inclusion probability. The complete binomial expansion equals that probability, and every coefficient is nonnegative. Subtracted average-codegree terms summed over \(j\ge4\) have size at most \(O_{i,s}(\mu_i\mu_s/n^4)\). Indeed their factors are \(M_iM_s\binom{2i}{j}\binom{2s}{j}/\binom Nj\) times a coefficient at most \(p^{2i+2s-j}\). For every fixed \(s\) and \(n\ge2s\) the exact \(\mu_s\) is comparable to \(N^2\alpha^s\), uniformly at large \(N\). Thus \(\mu_i/n^4=O_i(\alpha^{i-2})\).

Distinct-center pairs with \(l\) shared vertices and \(h\) complete alternating cycles contribute \(O_{i,s}(\mu_i\mu_s/n^l)\) when \(h=0\) and \(O_{i,s}(\mu_i\mu_s N^{h-1}/n^l)\) otherwise. This follows by placing the \(i+s-l\) open paths and \(h\) cycles of the two-colored graph, with at most \(O(q)\) placements each; a common doubled edge has at most one. A cycle forces bounded product order, with only \(O_{i,s}(q^3)\) center pairs instead of \(O(q^4)\). In the first case \(l\ge4\) already gives \(O_{i,s}(\alpha\mu_s)\). In the second \(l\ge4h,\ 2h\le i\), and
\[
 \mu_i N^{h-1}/n^{4h}=O_{i,s}(N^{1-h}\alpha^{i-2h}).
\]
For \(h=1\) the right-hand side is \(O(\alpha)\) since \(i\ge3\); for \(h\ge2\) it is \(O(N^{-1})=O(\alpha)\). This holds for all growth rates of \(n\) allowed above.

At the same center, nesting gives \(\binom{s}{i}\) smaller witnesses for each \(s\)-witness. Their probability is exactly \((n)_{2s}/(N)_{2s}\). Terms of degrees zero through three that the codegree identity omits from that probability are at most \(O_{i,s}(p^{2s+2i-3})\), hence a relative \(O_{i,s}(\alpha)\). A smaller witness sharing only \(l<i\) chords with the large witness has \(O_{i,s}(N^{i-l})\) choices and requires \(2(i-l)\) extra vertices. Its contribution is \(O_{i,s}(\mu_s\alpha^{i-l})\). These estimates prove the leading formula for witness covariances.

## Exact-threshold inversion

For prescribed \(n\) the identity
\[
 X_t=\sum_{i=t}^{\lfloor n/2\rfloor}(-1)^{i-t}\binom{i-1}{t-1}W_i
\]
is finite and exact. In \(\operatorname{Cov}(X_t,X_s)\) the absolute contribution of all terms with \(\max(i,j)>s\) is
\[
 O_{t,s}\!\left(N^2 \sum_{m>s} m^{t+s+4}\frac{(2\alpha)^m}{m!}\right)
 =O_{t,s}(N^2\alpha^{s+1})=O_{t,s}(\alpha\mu_s).
\]
The terms at maximum \(s\) have larger index exactly \(s\) in the second coordinate. The coefficient of \(\mu_s\) is \(\sum_{i=t}^{s}(-1)^{i-t}\binom{i-1}{t-1}\binom{s}{i}=1\) for \(t\ge3\). For \(t=1,2\), omit the deterministic witness orders 1 and 2, yielding the modified coefficients. When both thresholds are at most two, the first random terms are \(+W_3,-2W_3\); use the same sum bound starting at maximum four.

## Consequences for normal limits

For any fixed finite list \(3\le t\) with \(\mu_t\to\infty\) and \(\alpha\to0\), the joint normal limit for \(W_t\) in the critical-window proof uses only \(n\to\infty\), \(\mu_t\to\infty\), and \(n^2/N\to0\). Its small-overlap bounds are \(D_{t,j}p^{2t-j}=O_t(\mu_t/n^j)\) for \(j\le5\); the bound for \(6\le j\le2t\) is \(O_t(N^{-[j\ {\rm odd}]/2}\alpha^{(2t-j)/2})\). In the scalar connected-cluster argument replace \(q^{-\beta J}\) by \(n^{-J}\) and use \(\mu_t n^{-2t}\asymp N^{2-t}\). Proper lower-order Bernoulli projections vanish as \(\mu_t/n^4=O_t(\alpha^{t-2})\). The covariance identity gives \(\operatorname{Var}W_t=\mu_t(1+O_t(\alpha))\) for the nested-size transfer.

The full centered inversion is valid without a fixed truncation: from the diagonal uniform factorial bound and the triangle inequality,
\[
 \|(X_t-\mathbb E X_t)-(W_t-\mu_t)\|_2
 \le C_t N\sum_{j>t} j^{t+1}\frac{(2\alpha)^{j/2}}{\sqrt{j!}}
 =O_t(\sqrt{\mu_t}\sqrt{\alpha}).
\]
Thus the centered \(X_t/\sqrt{\mu_t}\) fluctuations at all those thresholds converge jointly to independent standard normals. A fixed finite truncation controlled only by an uncentered \(\mathbb E W_L\) does not give this assertion when, for example, \(n=\sqrt q/\log q\).

**Finite-field check.** Run **python work/conic_wide_covariance_check.py**. The script computes exact covariances by the colored-graph transfer recurrence and checks the full binomial covariance inversion for all ten pairs \(1\le t\le s\le4\), \(n=8\), at \(q=64,127,256,509\). At \(q=509\), \(\operatorname{Cov}(X_t,X_4)/\mu_4\), ordered by \(t=1,2,3,4\), is approximately \((2.921438,-4.819338,0.874361,1.023538)\); its limit is \((3,-5,1,1)\).
