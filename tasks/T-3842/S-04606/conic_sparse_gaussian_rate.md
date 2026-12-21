# A quantitative Gaussian comparison for sparse conic occupancies

Choose a uniform \(n\)-set on the rational conic over \(\mathbf F_q\). For any fixed finite list of thresholds \(t\ge3\), write \(W_t\) for the corresponding witness count, \(X_t\) for the number of qualifying centers, and \(\mu_t=\mathbf E W_t\). Suppose \(n\to\infty\), \(\rho=n^2/q\to0\), and every \(\mu_t\to\infty\) in the list. Then the bounded Lipschitz distance from the finite vector \(((X_t-\mathbf E X_t)/\sqrt{\mu_t})_t\) to independent standard normals is at most

\[
 C\left(\sqrt{\rho}+n^{-1/8}+\max_t \mu_t^{-1/8}\right).
 \tag{1}
\]

The constant depends only on the threshold list. The bound also holds for \(W_t\), centered at \(\mu_t\). The powers here come from a four-diagram bound and smoothing, and are not asserted sharp.

## Codegree errors and the four-support bound

For codegree \(D_{t,j}\), the maximum number of width-\(t\) witnesses through prescribed \(j\) labels, the bounds are \(O_t(q^{t+2-j})\) when \(j\le3\), and \(O_t(q^{t-\lceil j/2\rceil})\) when \(j\ge4\). Put \(p=n/(q+1)\) and \(k=2t\). For each proper degree \(4\le j<k\),

\[
 D_{t,j}p^{k-j}
  =O_t\!\left(\rho^{(k-j)/2}q^{-(j\bmod2)/2}\right)
  =O_t(\rho).
\]

At odd \(j=k-1\) use \(\sqrt{\rho/q}=n/q\le\rho\). The centered Bernoulli expansion and its orthogonality therefore give \(L^2\) error \(O(\sqrt\rho)\) after normalization when replacing the conditional-size-centered counts by their top multilinear polynomials. Projective triple transitivity cancels the degrees \(0,\ldots,3\). The uniform subtraction of the leading degree has relative variance \(O(q^{2-t})\), which is at most of order \(\rho\). The actual top variances differ from one by \(O(n^{-1}+\rho)\), using the identical-support bound and the fixed-size versus Bernoulli means.

Consider a connected collection of four top-degree witness supports in which every vertex appears at least twice. With the ordering of the sparse nested proof, let \(h\) be the number of intersection degrees at most three and let \(D\) be their sum. The absolute weighted count divided by \(\mu_t^2\) is at most \(C_t\mu_t^{h-1}n^{-D}\), with \(D\ge h\) and \(D\ge 2t(h-1)\). For \(h=0\) the bound is \(O(\mu_t^{-1})\), for \(h=1\) it is \(O(n^{-1})\), and for \(h\ge2\) it is \(O_t(q^{2-t})\). Thus with

\[
 A=\max_t\bigl(\mu_t^{-1}+n^{-1}+q^{2-t}\bigr)
\]

every needed four-cluster count is \(O(A)\).

## Gaussian replacement and interpolation

Use the standardized independent label variables in the top multilinear polynomials. A label-by-label Gaussian replacement matches two moments. The sum of the second moments of the derivatives of a component is bounded, and the sum of their fourth moments multiplied by \(p^{-1}\) is \(O(A)\), by the four-cluster bound. Cauchy–Schwarz bounds the accumulated third-order Taylor error on a smooth test by \(O(A^{1/2}\|D^3 f\|_\infty)\).

In the Gaussian polynomials, each intermediate self-contraction of a symmetric coefficient tensor has squared norm \(O(A)\), by the same four-support count. Each mixed contraction that does not exhaust both tensors has squared norm \(O(A^{1/2})\), by the self-contraction identity and Cauchy–Schwarz. The gradient interpolation argument of **conic_sqrt_gaussian_rate.md** then gives an error \(O(A^{1/4}\|D^2 f\|_\infty)\) relative to Gaussians of the actual top variances. Gaussian smoothing of a bounded Lipschitz test at scale \(A^{1/8}\) gives error \(O(A^{1/8})\). Changing the variances to one contributes \(O(n^{-1}+\rho)\).

## Returning to fixed size and to center counts

The exact codegree variance identity gives

\[
 \operatorname{Var} W_t(S_m)=\mu_t(m)(1+O_t(\rho+q^{-1}))
 \qquad(n/2\le m\le 2n).
\]

The proper-degree terms obey the same \(D_{t,j}p^{k-j}\) bounds. The top-degree finite-population coefficient differs from the one-witness inclusion probability by a relative \(O(p)\). The variance asymptotic is uniform on the interval. The conditional expectation between nested fixed sizes shows that the normalized squared difference between the two centered counts at \(n\) and \(m\) is \(O_t(|m-n|/n+\rho+q^{-1})\). Use \(m\) equal to the independent binomial sample size in the usual permutation coupling. Its expected relative deviation is \(O(n^{-1/2})\). The complement of \([n/2,2n]\) has exponentially small probability, while all counts are bounded by polynomials in \(q\) and \(n\) is polynomially large in \(q\) when a width-\(t\) witness mean diverges. The resulting \(L^2\) error is \(O(n^{-1/4}+\sqrt\rho)\).

Next the fixed-population variance bound for all witness orders and full binomial inversion give

\[
 \big\|(W_t-X_t)-\mathbf E(W_t-X_t)\big\|_2
   =O_t(\sqrt{\mu_t\rho}).
\]

Combining these errors proves (1); use \(q^{2-t}\le n^{-1}\) for \(t\ge3\) and \(n\le q+1\) up to a constant. The same proof gives a rate for any fixed linear combination of the normalized counts.

## Quantitative independence at an ordinary critical threshold

Fix \(r\ge4\) and take \(n\asymp q^{(r-2)/(2r)}\). For thresholds \(3\le t<r\), the normal comparison can be made jointly with the full marked Poisson process of \(r\)-chord centers. Use bounded Lipschitz tests of the finite Gaussian vector and arbitrary tests bounded by one of the marked process. The comparison with the independent product is bounded by the right side of (1), plus

\[
 O_r\left(q^{-\min((r-2)/(2r),\,2/r)}
       +\max_{3\le t<r}\mu_t^{-1/2}+n^{-1/2}\right).
\]

In the Bernoulli model, forcing any one rare witness changes the normalized top polynomial in \(L^2\) by \(O_t(n^{-1/2}+\mu_t^{-1/2})\). Separate the monomials by their nonempty intersection with that forced support and apply orthogonality outside it. The generator calculation is multiplied by the bulk test, as in the marked sparse-path proof. Its remaining error is the critical overlap bound. In the fixed-size transfer the expected number of changed rare witnesses is \(O(n^{-1/2})\), using the exact means at the two sample sizes and the binomial fluctuation. The replacement of witnesses by centers costs \(O(q^{-2/r})\). These estimates also preserve deterministic marks on the centers.
