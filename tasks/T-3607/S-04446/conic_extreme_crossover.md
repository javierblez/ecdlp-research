# A common centering for the conic maximum beyond the logarithmic window

Let \(N=q+1\), sample \(n\) conic points uniformly, and let \(H\) be the largest chord count of its secant centers. Write

\[
 m=\min(n,N-n),\qquad s=m/N,\qquad
 \lambda_\ast=Ns^2/2,\qquad \lambda_n=n^2/(2N),\qquad J=q^2+O(1).
\]

If \(\lambda_\ast/\log q\to\infty\), define \(a^\ast>\lambda_\ast\) by

\[
 a^\ast\log(a^\ast/\lambda_\ast)-a^\ast+\lambda_\ast
  +\tfrac12\log(2\pi a^\ast)+\log(1-\lambda_\ast/a^\ast)=\log J,
\]

and \(b^\ast=1/\log(a^\ast/\lambda_\ast)\). Then

\[
 \frac{H-\lambda_n-(1-s)(a^\ast-\lambda_\ast)}
      {(1-s)b^\ast}
 \Longrightarrow \operatorname{Gumbel}.
 \tag{1}
\]

This covers all sample sizes whose smaller side is asymptotically larger than \(\sqrt{q\log q}\). The formula uses the Poisson rate-function location with the fixed-size variance correction included.

## Joining the two regimes

First consider \(n=m\le N/2\). If \(s\le(\log N)^{-2}\), the logarithmic-and-larger mean theorem applies. Its centering is \(a^\ast\) and its scale \(b^\ast\). The shift from multiplying the excess \(a^\ast-\lambda_\ast\) by \(1-s\) is \(O(s\log N)\) on that scale, hence negligible.

If \(s>(\log N)^{-2}\), the dense quadratic moderate-deviation theorem applies and \(\lambda_\ast\gg(\log N)^3\). On this range the Poisson saddle center and scale are

\[
 a^\ast=\lambda_\ast+\sqrt{\lambda_\ast}\,A
             +o(\sqrt{\lambda_\ast} B),\qquad
 b^\ast\sim\sqrt{\lambda_\ast} B,
\]

where \(A=\sqrt{2\log J}-(\log\log J+\log(4\pi))/(2\sqrt{2\log J})\) and \(B=1/\sqrt{2\log J}\). The normal extreme location uses \(\sigma=\sqrt{\lambda_\ast}(1-s)\), so (1) follows on this range as well.

When \(n=N-m\), let \(T\) be the smaller complementary sample. At every center \(h\) the two samples satisfy the exact chord identity

\[
 K_h(S)-K_h(T)=(n-m)/2+F_h(T)-f_h/2 ,
\]

where \(f_h\le2\) is the number of rational fixed labels and \(F_h(T)\) is the number omitted from \(S\). The correction to the common shift is bounded by one. The scale in (1) tends to infinity, and \(\lambda_n-\lambda_\ast=(n-m)/2\), proving the claim.

## The large-side lattice at logarithmic mean

Suppose instead that the smaller side is the omitted sample \(T\), with \(\lambda_\ast/\log q\to\kappa>0\). Let \(r=a^\ast+O(1)\) be integral, and write \(\tau(r)=\Pr(\operatorname{Poisson}(\lambda_\ast)\ge r)\). In characteristic two,

\[
 \Pr\bigl(H(S)<q/2-m+r\bigr)
  =\exp(-J\tau(r))+o(1).
\]

In odd characteristic,

\[
 \Pr\bigl(H(S)<N/2-m+r\bigr)
  =\exp\!\left(-\tfrac{J}{2}(\tau(r)+\tau(r+1))\right)+o(1).
 \tag{3}
\]

Indeed the fixed labels in \(T\) affect these tests only if a fixed label is sampled at a center with at least \(r-1\) chords. Forcing a fixed label into \(T\) using uniform deletions can only decrease the chord count of that center. Thus the probability of such an exceptional center is at most \(2s\) times the expected number of centers with \(r-1\) or more chords. This is \(o(1)\), since the ratio of adjacent Poisson tails is bounded in this window. In the binary case the integer shift at an unmarked center is \(q/2-m\). In the odd case a nonsplit center contributes with shift \(N/2-m\), while an unmarked split center has shift one smaller. Apply the joint relative-tail law with threshold \(r\) in the nonsplit class and \(r+1\) in the split class. Both classes have asymptotic proportion \(1/2\), giving (3). The factor in the exponent relative to the small-side intensity is \((1+1/z_\kappa)/2+o(1)\), where \(z_\kappa\) is the limiting Poisson saddle radius.
