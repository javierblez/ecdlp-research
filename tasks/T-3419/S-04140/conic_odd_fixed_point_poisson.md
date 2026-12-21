# Rare split centers with sampled fixed points

Let \(q\) be odd, and choose a uniform \(m\)-set \(T\) on the rational points of a nonsingular conic over \(\mathbf F_q\). A split chord involution has two rational fixed labels and \((q-1)/2\) available chord pairs. Let \(Z_r^{(j)}\) count split centers with at least \(r\) completed pairs and at least \(j\) of their fixed labels in \(T\), for \(j=1,2\).

For \(r\ge2\) and either \(j=1,2\), use the critical exponent

\[
 \beta_{r,j}=\frac{r+j-2}{2r+j}.
\]

If \(m\sim c q^{\beta_{r,j}}\), \(c>0\), then

\[
 Z_r^{(j)}\ \Longrightarrow\
 \operatorname{Poisson}\left(\frac{\binom2j\,c^{2r+j}}{2^{r+1}r!}\right).
 \tag{1}
\]

Thus the one-fixed-label count at \(r=2\) is Poisson in odd characteristic, whereas its binary counterpart is three times a Poisson variable.

There is a different compound law at \(j=2,r=1\). If \(m\sim c q^{1/4}\), then \(Z_1^{(2)}\) is asymptotic in total variation to \(\kappa_p\) times a Poisson variable of finite-field mean

\[
 \frac{q(q^2-1)}{4\kappa_p}\frac{(m)_4}{(q+1)_4},
 \qquad
 \kappa_p=\begin{cases}2&\operatorname{char}\mathbf F_q\ne3,\\
                        6&\operatorname{char}\mathbf F_q=3.
          \end{cases}
 \tag{2}
\]

These are the two possible harmonic-quadruple multiplicities. Both (1) and (2) hold with asymptotic total variation error \(o(1)\) when compared with the corresponding finite-field witness means.

## Codegrees

An atom marks \(j\) of the two fixed labels of a split involution together with \(r\) of its completed pairs. It has \(k=2r+j\) labels. There are exactly

\[
 M_{r,j}=\frac{q(q+1)}2\binom2j\binom{(q-1)/2}{r}
\]

such choices. Its occurrence probability is \((m)_k/(q+1)_k\). Increasing \(r\) by one multiplies the critical mean by \(O(q(m/(q+1))^2)=o(1)\). For \(j=1\) the two-fixed witness mean at the same width is \(O(m/q)=o(1)\), so a qualifying center almost surely gives just one atom once repeated supports have been accounted for.

For a prescribed \(i\)-set \(A\), let \(e\) be the number of its labels marked as fixed and \(b\) the number of internal chord pairs determined by the center. The selected labels outside its marks force \(i-e-b\) pairs. For \(e=0\) the candidate numbers are \(O(q^2),O_r(q),O_r(1)\) when \(b=0,b=1,b\ge2\). For \(e=1\), specify the fixed label from \(A\) and put it at infinity. The involution is an affine reflection, of which there are \(q\) candidates, and an internal pair fixes it uniquely if present. For \(e=2\), specify both labels and the center is already determined. Consequently the maximum codegree is

\[
 O_r\!\left(q^{r+2-i}+q^{r-\lceil(i-j)/2\rceil}\right).
 \tag{3}
\]

Put \(p_m=m/(q+1)\). After multiplying by \(p_m^{k-i}\), the first term of (3) is \(O(q^{-i\beta_{r,j}})\) at the critical scale. The second is bounded by a constant times \(q^{\lfloor(k-i)/2\rfloor-(k-i)(r+2)/k}\), and \((r+2)/k>1/2\) for \(j\le2\). Both tend to zero uniformly over \(1\le i<k\) for fixed \(r,j\). The first moment times these factors bounds the total joint inclusion probability of pairs of intersecting atoms with different supports.

## Different centers on one support

Two atoms at the same center cannot have identical support unless identical. Consider different involutions \(h,g\) preserving the same support. Their nonidentity product \(u=hg\) has order \(d\le k\), because the support contains more than two points and all nonfixed orbits of \(u\) have length \(d\). There are \(O_r(q^3)\) choices of the pair at bounded order. In each case a free dihedral orbit of \(2d\) points costs at most \(O(q)\) placements.

For \(j=1\) the support size is odd. The product cannot have even order. Indeed for even order it is semisimple, and every nonfixed rotation orbit has even size. Its rational fixed labels, if any, must form a pair interchanged by \(h,g\). If \(h\) fixed both individually, \(h\) would commute with \(u\), so \(u=u^{-1}\). The unique nontrivial diagonal involution would then give \(u=h\) and \(g=1\), a contradiction. Thus an invariant set would have even size.

For odd \(d\), first suppose the two marked fixed labels differ. They lie on the same rotation orbit of size \(d\), because \(h,g\) are conjugate by a power of \(u\). This orbit is mandatory. Any other nonfixed rotation orbit invariant under a reflection has odd size and would force its other fixed label into the support, which is excluded by a one-fixed atom. The other nonfixed orbits occur in pairs. A pair of rational fixed labels of \(u\) may occur, with no free choice. If \(u\) is unipotent its common fixed label is outside the support in this case. Thus there are \(O_r(q^{3+\lfloor(2r+1-d)/(2d)\rfloor})=O_r(q^{r+1})\) common supports with different marks.

If the marked fixed labels agree, the two distinct affine reflections about infinity give a product of odd characteristic order, with this common fixed label present. All finite points in the support come in \(2d\)-orbits, as a reflection-invariant rotation orbit would contain the other fixed label. This is possible only when \(d\mid r\), so \(r\ge3\), and gives \(O_r(q^{3+r/d})=O_r(q^{r+1})\) common supports.

For \(j=2\) all fixed labels of both reflections are present. When \(u\) is unipotent its unique fixed label is common to the reflections, and their other fixed labels force a \(d\)-element orbit. Thus \(d+1\) labels are mandatory, with \(d\ge3\). When \(u\) is semisimple, the mandatory nonfixed rotation orbits have at least \(2d\) points. For odd \(d\) the two fixed labels of a given reflection belong to different such orbits, since a reflection on an odd cycle has just one fixed label. For even \(d\) the two reflections act with opposite offset parity on any common rotation orbit they preserve. One has two fixed labels on it and the other none. Hence at least two separate orbits are needed to supply both fixed pairs. Any eigenpoint pair of \(u\) is optional and determined. In either case all remaining nonfixed orbits occur in \(2d\)-orbits, since both fixed labels of each reflection have already been accounted for. The number of common supports is therefore bounded by \(O_r(q^{3+\lfloor(r-1)/2\rfloor})=O_r(q^{r+1})\) for \(r\ge2\).

In all these cases with \(r\ge2\), the common-support count is \(O_r(q^{r+1})\), one power smaller than the total witness count. Together with (3), the forcing coupling of **conic_poisson_limit.md** gives (1). Disjoint atoms contribute only \(O(1/m)\) after normalization by the bounded mean, while the overlap contributions just proved tend to zero.

At width two the ordered duplicate counts are especially simple. Write \(G=q(q^2-1)\). They are

\[
\begin{aligned}
 D_{2,1}&=G\bigl([3\mid q-1]+2[5\mid q^2-1]+[p=5]\bigr),\\
 D_{2,2}&=G\bigl(\tfrac14[q\equiv1\bmod4]+\tfrac12[p\ne3]+[p=5]\bigr).
\end{aligned}
\]

For one marked label per center, a split product of order three permits one three-vertex path and the shared chord. A semisimple product of order five permits one five-vertex path. In each case a split-split pair has two such paths to choose from. In characteristic five, the unipotent product gives only one five-vertex path, and its common fixed label is outside the support. For two marked labels per center, a split product of order two permits two two-vertex paths and a common chord precisely for the split-split pairs occurring at \(q\equiv1\bmod4\). A semisimple product of order three permits both three-vertex paths, and the unipotent order-five case uses the common fixed label and its five-vertex path. The pair multiplicities give the displayed factors. The exact component polynomial in **conic_marked_support_pairs.py** uses a factor \(1+x^v y^a z^b\) for each component with \(v\) labels and \(a,b\) fixed labels of the respective colors. It extracts the common supports with both prescribed fixed-label counts.

## Harmonic quadruples at \(r=1,j=2\)

With the two fixed labels normalized to \(0,\infty\), the completed pair has coordinates \(x,-x\), \(x\ne0\). The resulting unordered four-set is a harmonic quadruple. The three partitions of a quadruple into two pairs give three possible choices of a fixed pair and a moved pair, with either pair allowed to play the fixed role. In a harmonic quadruple exactly one partition is harmonic, except in characteristic three where all three are. Indeed the cross-ratio representatives at the three partitions are \(-1,2,1/2\), up to reciprocation. The latter two agree with \(-1\) only in characteristic three. Interchanging the role of the two pairs in one partition leaves its harmonic property unchanged. This gives multiplicity \(\kappa_p\) on each harmonic support.

The family of harmonic blocks is projectively invariant and has size \(q(q^2-1)/(4\kappa_p)\), the witness count divided by this constant multiplicity. Triple transitivity gives constant codegrees \(O(q^{3-i})\) in degrees \(i=1,2,3\). At \(m\asymp q^{1/4}\) its total normalized overlap probability is \(O(q^{-1/4})\), and the force-and-delete coupling gives a Poisson law for the number of selected harmonic blocks. A center with an additional completed pair and both fixed labels has witness mean \(O(q^{-1/2})\) at this scale. This proves (2), including total variation error \(O(q^{-1/4})\) compared with the indicated scaled Poisson law.

## Simultaneous ordinary and complementary thresholds

At the two-fixed-label critical scale for width \(r\), the unrestricted threshold \(2r+2\) has bounded nonzero mean. For \(r\ge2\) its count and \(Z_r^{(2)}\) converge to independent Poisson variables. At \(r=1\) its count is asymptotically independent of the compound law in (2). Indeed the ordinary atom has \(4r+4\) labels, more than the \(2r+2\) of a marked atom. Its codegree times the probability for additional labels tends to zero at every possible overlap, just as in **conic_binary_fixed_point_poisson.md**.

For the complement \(S\) of \(T\), set \(B=(q+1)/2-m\). At a nonsplit center \(K_h(S)=B+K_h(T)\). At a split center \(K_h(S)=B-1+K_h(T)+f_h(T)\), where \(f_h(T)\in\{0,1,2\}\) counts its fixed labels in \(T\). Thus at the shifted threshold \(B+r+1\) the difference from the count at \(r+1\) in \(T\) gains the split centers with \(K_h(T)=r\) and \(f_h(T)=2\), and loses those with \(K_h(T)=r+1\) and \(f_h(T)=0\). The gained count has the law in (1) or (2) when sampled at its two-fixed-label critical exponent.

## Joint maxima at the unrestricted critical scale

Take \(m\sim c q^{(s-2)/(2s)}\) for fixed \(s\ge3\), and put \(\Lambda=c^{2s}/(2^s s!)\). Write \(H(U)=\max_h K_h(U)\). The joint law of \((H(T),H(S)-B)\) has the following limiting masses.

| Pair of maxima | Limiting probability |
|---|---:|
| \((s,s)\) | \(1-e^{-\Lambda/2}\) |
| \((s,s-1)\) | \(e^{-\Lambda/2}(1-e^{-\Lambda/2})\) |
| \((s-1,s-1)\) | \(e^{-\Lambda}\) |

At this scale the unrestricted critical process gives independent counts of the nonsplit and split centers at threshold \(s\), each with limiting mean \(\Lambda/2\). No center reaches \(s+1\) with probability tending to one. The expected number of split \(s\)-witnesses with at least one fixed label present is \(O(m/q)=o(1)\). Split \((s-1)\)-witnesses having both fixed labels present have expectation \(O(q^{-1})\), since their unrestricted mean is \(O(q^{2/s})\) and the two extra named labels cost \(O((m/q)^2)\). Thus only nonsplit centers can yield the shifted complementary maximum \(s\).

A nonsplit center with at least \(s-1\) completed pairs exists with probability tending to one. For the \((s-1)\)-witness family restricted to nonsplit centers, the first three degrees of the fixed-size variance identity still cancel by projective invariance. The higher codegrees times the probability for additional labels are bounded in \(m=o(\sqrt q)\), so its variance is bounded by a constant times its mean. That mean diverges. No more than a bounded expected number of centers at threshold \(s\) need be removed to distinguish the \((s-1)\)-witnesses from the corresponding centers. Thus both maxima are at least the displayed lower levels with probability tending to one. The independent split and nonsplit critical counts now give the table.

## Exact finite checks

Run **python3 conic_odd_fixed_point_check.py**. Direct projective incidence gives the harmonic multiplicities in fields of order \(3,5,7,9,11,13,27\), and verifies 2,544 complementary threshold identities. The accompanying data also records equal-support pairs at width two for each of the marked families.
