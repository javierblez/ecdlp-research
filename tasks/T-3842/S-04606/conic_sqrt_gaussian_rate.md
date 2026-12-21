# A quantitative normal approximation for square-root-scale witness counts

Let \(N=q+1\), sample \(n\) conic points uniformly, and assume \(n/\sqrt N\) stays in a compact subinterval of \((0,\infty)\). For finitely many fixed thresholds \(t\ge3\), form the vector

\[
 V_q=\left(\frac{W_t-\mathbf E W_t}{q}\right)_t,\qquad
 \lambda_q=n^2/(2N).
\]

With independent standard normals \(Z_\ell\), put

\[
 G_q=\left(\sum_{\ell=3}^t
      \frac{\lambda_q^{t-\ell}}{(t-\ell)!}
      \sqrt{\frac{\lambda_q^\ell}{\ell!}}\,Z_\ell\right)_t .
\]

Then the bounded Lipschitz distance between \(V_q\) and \(G_q\) is \(O(q^{-1/16})\), with a constant depending on the thresholds and the compact interval. The estimate uses the actual \(\lambda_q\), so the sampling ratio does not need to converge at a prescribed rate.

## Rate for the connected-cluster bound

In the proof of **conic_sqrt_fluctuations.md**, consider a connected collection of four supports of the same top degree \(k=2\ell\), with every vertex appearing at least twice. With the notation of that proof, its normalized absolute weight sum is bounded by \(q^{2(h-1)}n^{-H}\), where \(H\ge h\) and \(H\ge k(h-1)\). If \(h=0\) the bound is \(O(q^{-2})\). If \(h=1\) it is \(O(q^{-1/2})\). If \(h\ge2\) it is at most \(O(q^{(2-\ell)(h-1)})=O(q^{-1})\). This gives \(O(q^{-1/2})\) for the normalized four-cluster count.

Consequently the standardized Bernoulli-to-Gaussian replacement has error at most \(Cq^{-1/4}\|D^3 f\|_\infty\) for each smooth test \(f\) of the finite vector. In the Taylor estimate, \(\sum_x\mathbf E V_x^2=O(1)\) for each coordinate derivative at label \(x\), and \(\sum_x p^{-1}\mathbf E V_x^4=O(q^{-1/2})\) by this four-cluster bound. Cauchy–Schwarz gives the stated power for the third moments of the derivatives.

## Rate after Gaussian replacement

Write \(P_i\) for a top-degree multilinear polynomial in the standard Gaussian inputs, of degree \(k_i\), and \(f_i\) for its symmetric coefficient tensor in the ordered-coordinate convention. Let

\[
 \Gamma_{ij}=k_i^{-1}\langle\nabla P_i,\nabla P_j\rangle,\qquad
 \Sigma_{ij}=\mathbf E[P_iP_j].
\]

The diagonal-free polynomials satisfy \((\Delta-x\cdot\nabla)P_i=-k_i P_i\). Gaussian integration by parts gives \(\mathbf E[\Gamma_{ij}]=\Sigma_{ij}\), and when testing a function of the vector \(P\) it gives

\[
 \mathbf E[P_i\, f(P)]
   =\sum_j \mathbf E[\Gamma_{ij}\,\partial_j f(P)] .
\]

For an independent Gaussian vector \(Z\) of covariance \(\Sigma\), apply this identity and the ordinary Gaussian integration by parts to the path \(\sqrt u P+\sqrt{1-u}Z\), \(0<u<1\). Its expectation under a twice differentiable test has derivative

\[
 \frac12\sum_{ij}\mathbf E[(\Gamma_{ij}-\Sigma_{ij})\,
       \partial_{ij} f(\sqrt u P+\sqrt{1-u}Z)].
\]

It remains to bound \(\operatorname{Var}\Gamma_{ij}\). In the Wick expansion of its square, the gradient contraction connects the first pair of tensors \(f_i,f_j\), and connects the second pair as well. The terms supported on two disconnected pairs are exactly \((\mathbf E\Gamma_{ij})^2\). For a connected pattern, contract each pair over all indices joining its two tensors. Both pairs contract over the same number \(v\ge1\) of indices, since the total tensor orders on both sides are \(k_i+k_j\) and the remaining indices join across the two sides. The contraction cannot exhaust both tensors in a connected pattern. Cauchy–Schwarz bounds the remaining sum by \(\|f_i\otimes_v f_j\|^2\). There are only boundedly many patterns.

The self-contraction squared norms used in the fixed-size proof are now \(O(q^{-1/2})\) at each intermediate order. For mixed orders use

\[
 \|f_i\otimes_v f_j\|^2
 =\langle f_i\otimes_{k_i-v} f_i,\ f_j\otimes_{k_j-v} f_j\rangle.
\]

At least one factor has an intermediate contraction and norm \(O(q^{-1/4})\), and the other is bounded. Hence \(\operatorname{Var}\Gamma_{ij}=O(q^{-1/4})\). Integration over \(u\) bounds the Gaussian-input test error by \(Cq^{-1/8}\|D^2 f\|_\infty\). The actual top-degree covariance \(\Sigma\) differs from the intended diagonal covariance \(\lambda_q^\ell/\ell!\) by \(O(q^{-1/2})\) at each degree by the support count and the factors \(1-p\). The corresponding Gaussian vectors can be coupled with \(L^2\) difference \(O(q^{-1/2})\).

## Transfer and smoothing

The \(L^2\) error of the Bernoulli conditional-size approximation for the scaled finite vector is \(O(q^{-1/4})\), by the odd-degree bound and the smaller even-degree and degree-four errors. For the transfer between the Bernoulli sample size \(K\) and the prescribed \(n\), condition on \(K=m\) under nested uniform sampling. Uniformly for \(n/2\le m\le2n\), the variance formula and the conditional expectation between sizes give

\[
 \mathbf E\left|
    \frac{Z_t(m)-Z_t(n)}q
 \right|^2\ll_t \frac{|m-n|}{n}+q^{-1/2},
\]

where \(Z_t\) denotes centering separately at each prescribed size. Indeed the limiting variance polynomial is Lipschitz in \(m^2/(2N)\) on that interval, and the conditional-expectation coefficient between sizes differs from one by \(O_t(|m-n|/n)\). Since \(\mathbf E|K-n|\le\sqrt n\), the transfer has \(L^2\) error \(O(q^{-1/8})\). Outside that interval the binomial tail is exponentially small, and a fixed witness count is bounded by a fixed power of \(q\).

Finally convolve a bounded 1-Lipschitz test with a Gaussian of scale \(\delta\). The test error is \(O(\delta)\) and the second and third derivative bounds are \(O(\delta^{-1})\) and \(O(\delta^{-2})\), by differentiating the Gaussian density and using the Lipschitz bound. The total comparison error is

\[
 O(\delta+q^{-1/4}\delta^{-2}+q^{-1/8}\delta^{-1}+q^{-1/8}).
\]

Taking \(\delta=q^{-1/16}\) gives the rate.
