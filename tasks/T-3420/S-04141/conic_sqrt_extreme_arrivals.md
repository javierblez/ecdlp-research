# Poisson arrival times of extreme chord centers

Put the rational points of a nonsingular conic over \(\mathbf F_q\) in a uniformly random order. For each chord center \(h\) let \(L_{q,h}(r)\) be the least sample size at which it has \(r\) completed chords. Take \(n/\sqrt{q+1}\to c>0\), \(r\to\infty\), and \(r=O(\log q/\log\log q)\). Define

\[
 \lambda_q=\frac{n^2}{2(q+1)},\qquad
 b_q=e^{-\lambda_q}\frac{\lambda_q^r}{r!},\qquad
 \tau_{q,h}=2r\log\frac{L_{q,h}(r)}{n}.
\]

There are \(J=q^2+O(1)\) centers. Suppose \(Jb_q\to a_0\in[0,\infty)\). Then the point process of \(\tau_{q,h}\) converges to a Poisson point process on \(\mathbf R\) of intensity \(a_0 e^x\,dx\). Counts on \((-\infty,x]\) are also included in this convergence. If the centers are partitioned into finitely many deterministic classes having limiting proportions \(\theta_i\), the class processes converge jointly to independent Poisson processes of intensities \(\theta_i a_0 e^x\,dx\).

The arrival processes are asymptotically independent of the Gaussian bulk path in **conic_sqrt_nested_process.md**. For \(a_0>0\), in particular the first \(r\)-chord appearance has the limiting survival function

\[
 \Pr\bigl(\min_h \tau_{q,h}>x\bigr)\ \longrightarrow\
       \exp(-a_0 e^x).
\]

The time window corresponds to changes in the sample size of order \(n/r\).

## Several observation times

For a fixed real \(x\) let \(m_q(x)=\lfloor n e^{x/(2r)}\rfloor\). The event \(\tau_{q,h}\le x\) is exactly the event of at least \(r\) completed chords at size \(m_q(x)\). Write \(p_i=m_q(x_i)/(q+1)\) for any fixed finite sequence of thresholds \(x_i\) in a compact interval. Work first with independent uniform arrival times for the labels, and observe center \(h_i\) at probability \(p_i\).

Choose a witness of width \(r+d_i\) at each of \(k\) distinct centers, with fixed bounded offsets \(d_i\ge0\). Denote by \(D\) the sum of endpoint collisions across the chosen lists. For any label shared by several lists, its actual selection probability is the smallest deadline probability of those lists. The ratio of the actual simultaneous selection probability to the product with separate copies of the shared labels lies between \(1\) and \(p_{\min}^{-D}\), where \(p_{\min}=\min_i p_i\). Since \(p_{\min}\asymp q^{-1/2}\), the collision expansion of **conic_sqrt_maximum.md** shows that the expectation of the upper bound over the chord choices is \(1+o(1)\), uniformly over all distinct centers and bounded offsets. Hence the mixed witness moment is

\[
 (1+o(1))\prod_{i=1}^{k}
      \binom{\#\text{available chords of }h_i}{r+d_i}p_i^{2(r+d_i)} .
 \tag{1}
\]

There is an alternative direct check of (1) at fixed sample sizes. Given all the witness endpoints, assign each label to its earliest required sample size. If there are \(v_j\) labels assigned to the \(j\)-th of the ordered sample sizes \(m_j\), their exact simultaneous inclusion probability is

\[
 \frac{\prod_j(m_j-v_1-\cdots-v_{j-1})_{v_j}}
      {(q+1)_{\sum_j v_j}}.
\]

Expose the positions of those labels in the random permutation in deadline order. The previously exposed positions lie in every subsequent deadline, which gives the formula. Its ratio to \(\prod_j(m_j/(q+1))^{v_j}\) is \(1+O(r^2/n)\) uniformly for \(O(r)\) named labels. Thus the same witness estimate holds in the prescribed-size model.

## From witness counts to appearance times

For each fixed list of distinct centers \(h_i\), the joint probability of exceeding \(r\) at deadlines \(x_i\) is

\[
 b_q^k\left(\prod_i e^{x_i}+o(1)\right).
 \tag{2}
\]

To pass from (1) to (2), first count the events where each center has exactly \(r\) chords by marking \(r\) chords and using finite Bonferroni bounds to exclude additional ones. At a fixed total offset \(j=\sum d_i\), the relative moment term after accounting for the markings has limit \((k c^2/2)^j/j!\). Indeed each factor is \(\binom{\#\text{available chords}-r}{d_i}p_i^{2d_i}\). Taking the odd and even truncations and then letting their order increase supplies \(\prod_i e^{-\lambda_q(x_i)}\) to relative error \(o(1)\), with \(\lambda_q(x_i)=m_q(x_i)^2/(2(q+1))\). Terms where at least one center is above \(r\) are relatively \(O(1/r)\) by (1) at width \(r+1\). Finally

\[
 \lambda_q(x_i)^r/\lambda_q^r\to e^{x_i},
 \qquad e^{-\lambda_q(x_i)}/e^{-\lambda_q}\to1 .
\]

The floor only contributes \(O(r/n)=o(1)\) to the logarithm of the first ratio. This proves (2) uniformly over the choices of centers.

For disjoint fixed intervals \(I_j=(u_j,v_j]\), use inclusion–exclusion on their endpoints in (2). The joint probability that prescribed different centers appear in their prescribed intervals is

\[
 b_q^k\left(\prod_{i=1}^{k}\int_{I_{j(i)}}e^x\,dx+o(1)\right),
\]

also when some intervals start at \(-\infty\). Summing over ordered distinct centers in each deterministic class gives convergence of all joint factorial moments to those of independent Poisson counts. The first moments bound the total mass on compact intervals uniformly, and the endpoints have zero limiting mass. Finite interval partitions therefore give convergence of the marked point processes as well.

## Independence of the nested bulk path

For joint limits with the Gaussian bulk, return to independent arrival times first. Conditionally on a tuple of witnessing chord lists, at most \(O(r)\) labels are forced to lie before specified deadlines. This conditioning only changes the arrival variables at those labels. The forcing estimate from **conic_sqrt_extreme_independence.md** applies to each of a fixed finite collection of bulk top-degree polynomials at fixed support parameters. Even if a forced label's bulk sampling indicator has a different deadline, its coupled change is at most one. The \(L^2\) proof uses only orthogonality outside the forced set. The uniform error thus still tends to zero.

With a bounded nonnegative Lipschitz test of the finite bulk vector as weight, all estimates (1)–(2) hold with its unconditioned expectation as an additional factor. This follows by conditioning on each witness and then using the nonnegative Bonferroni bounds. The endpoint differences and factorial moment argument preserve the weighted factorization. The limiting independent Poisson law is determined by these moments, or directly by the Bonferroni formula for each finite interval-count vector.

Couple the Bernoulli cutoffs and prescribed sample sizes by their common arrival permutation. The number of labels at each of the finitely many cutoffs differs from its mean size by at most \(n^{2/3}\) with probability tending to one. The \(r\)-witness mean at each cutoff is bounded, and its change in this range is \(O(r n^{-1/3})\). By monotonicity all marked cutoff vectors agree on the coupling with probability tending to one. The uniform time-change argument for the bulk path transfers its finite-dimensional joint limits at the same time. Finally the bulk tightness and the Poisson interval count bounds imply joint process convergence and independence of the full limiting path.

## Exact finite checks

Run **python3 conic_nested_arrivals_check.py**. The script constructs all pairs of chords at projective centers directly and exhausts nested samples in fields of order \(7,8,9,11\). It compares the ordered-deadline formula with 1,080 exact mixed witness moments, checks 864 finite occupancy inversions, and checks 36 nested witness covariances.
