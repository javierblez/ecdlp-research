# Fluctuations along nested conic supports

Take the rational points of a nonsingular conic over \(\mathbf F_q\) in a uniformly random order and use the first \(\lfloor c\sqrt{q+1}\rfloor\) points as the support at parameter \(c\). Let \(F_q(c,z)\) be the generating function of occupancy on the chord centers, as in **conic_sqrt_fluctuations.md**. Write \(\lambda(c)=c^2/2\). On any compact positive parameter interval \(I=[a,b]\), the linearly interpolated centered process

\[
 q^{-1}\left(F_q(c,z)-\mathbf E F_q(c,z)\right)
\]

converges in law, uniformly in \(c\in I\) and locally uniformly in \(z\), to

\[
 \mathcal G_c(z)=
 e^{\lambda(c)(z-1)}
 \sum_{\ell=3}^{\infty}
   (z-1)^\ell B_\ell\!\left(\frac{\lambda(c)^\ell}{\ell!}\right),
 \tag{1}
\]

where \(B_\ell\) are independent standard real Brownian motions. The process uses the same Brownian motion across all support sizes at each degree. In particular with \(u=z-1\), \(v=w-1\), \(\lambda_*=\min(\lambda(c),\lambda(d))\), its covariance kernel is

\[
 \mathbf E[\mathcal G_c(z)\mathcal G_d(w)]
 =e^{\lambda(c)u+\lambda(d)v}
    \left(e^{\lambda_*uv}-1-\lambda_*uv-\frac{(\lambda_*uv)^2}{2}\right).
 \tag{2}
\]

This gives simultaneous limits for any finite list of occupancy bins collected along the nesting.

## Independent arrival times

Give each label an independent uniform arrival time in \([0,1]\) and initially sample the labels arrived by \(p_c=c/\sqrt{q+1}\). If \(\xi_x(c)\) indicates that label \(x\) has arrived, then \(m_x(c)=(\xi_x(c)-p_c)/(1-p_c)\) is a martingale for the arrival filtration. Indeed after arrival it stays at one, and when the label has not arrived the conditional chance of arrival by \(p_d\) is \((p_d-p_c)/(1-p_c)\). Products on distinct labels are also martingales by independence of their future arrivals conditional on the filtration. For a fixed \(\ell\ge3\) define the top-degree martingale

\[
 M_{\ell,q}(c)=q^{-1}
  \sum_{\lvert A\rvert=2\ell} L_\ell(A)\prod_{x\in A}m_x(c).
\]

At any parameter \(c\),
\(\mathbf E[m_x(c)^2]=p_c/(1-p_c)\).
The diagonal and duplicate-support estimates for \(L_\ell\) give its limiting variance \(\lambda(c)^\ell/\ell!\). For \(c\le d\), the covariance of this martingale at the two parameters equals its variance at \(c\). At different degrees the covariance is zero, since two unequal supports leave a label appearing only once. The limit covariance is therefore that of the independent time-changed Brownian motions in (1).

For joint Gaussianity at finitely many times, the Gaussian replacement argument for the fixed-size limit uses the same connected-cluster estimate. In place of one standardized variable, replace the finite vector of standardized centered arrival indicators belonging to each label by a centered Gaussian vector with the matching covariance. Taylor terms of degrees one and two cancel for each replacement. The mixed absolute moments of a vector's coordinates of total degree \(m=2,3,4\) are \(O(p_b^{1-m/2})\) by Hölder, since the times range over a positive compact interval. Labels appearing only once still give zero. In the fourth-moment estimate for derivatives, for a given fixed coordinate polynomial every selected support contains the replaced label and hence forms a connected cluster with the other supports. The sum of the fourth derivative moments times \(p_b^{-1}\) tends to zero, uniformly in the mixed input. The first- and second-moment estimates of the fixed-size proof continue to apply. For the Gaussian-input moment argument one can represent each correlated Gaussian vector as a linear transformation of independent Gaussians at that label. A tensor index then specifies a label and a coordinate in a fixed-dimensional vector. The scalar coefficients used in the cluster bounds change only by bounded dimension-dependent factors. The same vanishing contractions and Wick expansion give a Gaussian limit with the covariances above.

## Tightness of the top-degree process

On a fixed positive interval \(I\), the martingale variance formula and (4), (8) from the fixed-size proof give

\[
 \mathbf E\lvert M_{\ell,q}(d)-M_{\ell,q}(c)\rvert^2
 \le C_{I,\ell}(d-c)\qquad(c\le d).
\]

For example differentiate the exact variance, which is \(q^{-2}\sum_A L_\ell(A)^2 (p_c/(1-p_c))^{2\ell}\), and use \(p_c=c/\sqrt{q+1}\). In the fourth moment of the increment, the disjoint two-by-two components contribute at most \(3(\mathbf E\lvert M_{\ell,q}(d)-M_{\ell,q}(c)\rvert^2)^2\). Indeed, an intersection-graph component of size two can contribute only when its two supports coincide. The pair weights are nonnegative squared increments, so dropping disjointness gives the bound. Components with one support or any label appearing only once vanish. Connected collections of four supports contribute \(o(1)\), uniformly on \(I\), by the same weighted cluster estimate. One can expand the increment terms at the two times and bound the label moments by \(O(p_b)\) for products of two, three or four factors \(m_x\). It follows that

\[
 \mathbf E\lvert M_{\ell,q}(d)-M_{\ell,q}(c)\rvert^4
 \le C_{I,\ell}(d-c)^2+o(1).
\]

On intervals of a grid of mesh \(\delta\), Doob's \(L^4\) inequality bounds the probability of a large oscillation by a constant times \(\epsilon^{-4}(\delta^2+o(1))\) for each block. Union over \(O_I(\delta^{-1})\) blocks and take \(q\to\infty\) before \(\delta\downarrow0\). This gives tightness in the uniform-modulus sense and every limit has continuous paths. Thus any finite set of top-degree processes has the joint Brownian limit.

## Removing size fluctuations uniformly

The Bernoulli expansion used in the fixed-size proof remains valid at every parameter. Each degree-\(j\) sum becomes a martingale after replacing the factors \(\xi_x(c)-p_c\) by \(m_x(c)\). The coefficient \(p_c^{2t-j}(1-p_c)^j\) is bounded by a constant times its value at the right endpoint, for fixed \(t,j\) and \(c\in I\). The error martingales from (5)–(7) of the fixed-size proof have squared norms \(o(q^2)\) after weighting at that endpoint. Doob's \(L^2\) inequality therefore gives the approximation uniformly over \(I\). The conditional-size-centered \(t\)-witness count divided by \(q\) has the limit

\[
 \sum_{\ell=3}^{t}\frac{\lambda(c)^{t-\ell}}{(t-\ell)!}
            B_\ell\!\left(\frac{\lambda(c)^\ell}{\ell!}\right).
 \tag{3}
\]

Since arrival times have no ties almost surely, their order gives a uniform permutation. At each fixed \(c\) the Bernoulli size divided by \(\sqrt{q+1}\) tends in probability to \(c\), by its binomial variance. Monotonicity and a finite grid argument make this convergence uniform on compact intervals. Its inverse clock, which samples just as the \(\lfloor c\sqrt{q+1}\rfloor\)-th point arrives, is uniformly within \(o_{\mathbb P}(1)\) of the nominal parameter. Use a slightly larger compact interval to treat endpoints. The tightness with continuous limit just proved allows this time change. At the changed time the conditional mean is exactly the prescribed-size witness mean. This gives (3) for the nested uniform supports.

## Summing all witness orders

Let \(Z_t(m)\) be the prescribed-size centered witness count at the first \(m\) points in the permutation. Then \(Z_t(m)/(m)_{2t}\) is a reverse martingale for \(m\ge2t\) with respect to the decreasing filtration of the current set and all later sets. The conditional expectation identity follows by retaining a given witness in a uniform subsample. If \(m_0\) is the larger of \(2t\) and the lowest sample size in \(I\), and \(m_1\) is the highest, Doob's inequality gives

\[
 \left\|\max_{m_0\le m\le m_1}|Z_t(m)|\right\|_2
 \le 2\frac{(m_1)_{2t}}{(m_0)_{2t}}\,
          \|Z_t(m_0)\|_2.
\]

Below \(m_0=2t\) the count is zero. The ratio is at most \((e m_1/m_0)^{2t}\), since \((m_0)_{2t}\ge(m_0/e)^{2t}\) by comparison with the factorial at \(m_0=2t\). This loss is only exponential in \(t\) on a compact positive interval. The bound (11) in the fixed-size proof then makes the generating-function tails summable in \(L^2\) uniformly in \(c\in I\) and on each compact disk in \(z\). The Brownian series has the same property by Doob's inequality. Summing (3) gives (1), and Brownian covariance gives (2). The vanishing uniform modulus makes the same statement valid for linear interpolation between the discrete sample sizes.
