# Poisson approximation with exact appearance ranks

Take a uniformly random permutation of \(N\) labels and observe its first \(m\) positions. The atoms \(\alpha\) are specified labeled witnesses, with supports \(A_\alpha\) of size \(k_\alpha\le K\), where \(K\) is fixed. Several atoms may have the same support. Write

\[
 L_\alpha=\max_{x\in A_\alpha}\operatorname{rank}(x),\qquad
 p_\alpha=\frac{\binom m{k_\alpha}}{\binom N{k_\alpha}},\qquad
 \Lambda=\sum_\alpha p_\alpha.
\]

Keep the atom \(\alpha\) and its exact appearance rank \(L_\alpha\) if \(L_\alpha\le m\). Let \(\Pi\) be the process of independent Poisson atoms at all pairs \((\alpha,s)\) with \(k_\alpha\le s\le m\), of intensity

\[
 \nu_{\alpha,s}=\frac{\binom{s-1}{k_\alpha-1}}{\binom N{k_\alpha}}.
\]

For \(m\ge 4K\) the total variation distance of the two processes is bounded by a constant depending on \(K\) times

\[
 \frac{\Lambda^2}{m}+\sum_\alpha p_\alpha^2
 +\sum_{\substack{\alpha\ne\gamma\\A_\alpha\cap A_\gamma\ne\varnothing}}
       \frac{\binom m{|A_\alpha\cup A_\gamma|}}
            {\binom N{|A_\alpha\cup A_\gamma|}}.
 \tag{1}
\]

The last sum is over ordered pairs. In particular any critical witness law proved by bounding that overlap sum also applies to the entire marked path up to sample size \(m\), with the same error exponent as its terminal witness law.

## Coupling at a prescribed appearance rank

Fix \(\alpha,s\), and take a uniform \(k_\alpha\)-subset \(R\) of \(\{1,\ldots,s\}\) containing \(s\), independently of the original permutation. Let \(P\) be the original rank set of \(A_\alpha\). Move the witnesses at ranks in \(P\setminus R\) into \(R\setminus P\), placing the displaced labels into the vacated ranks in any fixed bijective order. Assign the labels of \(A_\alpha\) in their original relative order to the ranks of \(R\) in increasing order. Given \(P,R\), the order of the \(A_\alpha\) labels is uniform. The original outsider assignment is uniform and the relocation maps its available slots bijectively to the complement of \(R\). Thus the modified permutation is exactly uniform conditional on \(L_\alpha=s\).

If \(A_\gamma\) is disjoint from \(A_\alpha\), its labels can change position only if some original \(\gamma\)-label is in \(R\setminus P\). Since all these source positions lie in the first \(m\), no outsider can enter the first \(m\) from outside. A disjoint witness can lose its mark or change appearance rank only if it was initially present. Conditional on its initial presence, its rank set is uniform in the first \(m\) and remains independent of \(R\). The chance that it meets \(R\) is at most \(k_\alpha k_\gamma/m\). Any such alteration changes at most two coordinates in the rank process, accounting for the disjoint term of (1).

For overlapping supports, count at most the initial presence of \(\gamma\) plus its conditional presence. Averaging over \(s\) with weights \(\nu_{\alpha,s}\) makes the second quantity the joint probability of both supports in the first \(m\), and makes the first quantity \(p_\alpha p_\gamma\). The latter is bounded by a constant times the joint probability when \(m\ge4K\), by the fixed-size inclusion formula. Finally the term of the conditioned witness itself, with its forced mark removed, is just its initial atom if present, giving \(\sum_\alpha p_\alpha^2\). Applying the finite immigration-death generator inequality of **conic_poisson_limit.md** on the atom-rank space proves (1).

## Application to chord appearance processes

For ordinary \(r\)-chord witnesses with fixed \(r\ge3\), take \(k=2r\) and horizon \(m=\lfloor Cq^{(r-2)/(2r)}\rfloor\). The disjoint and overlapping estimates of the quantitative Poisson proof give the same total variation rate as for the terminal process. With probability tending to one no center has more than \(r\) completed pairs by the horizon. Thus retaining the center and the exact rank of its first appearance gives the projected Poisson approximation. At sample size \(\lfloor x q^{(r-2)/(2r)}\rfloor\), the limiting cumulative intensity for all centers is \(x^{2r}/(2^r r!)\). Marking by the two conjugacy classes in odd characteristic splits it equally.

For the binary and odd fixed-point families, use \(k=2r+j\) and the corresponding exponent \((r+j-2)/(2r+j)\). The terminal-law proofs bound exactly the overlaps in (1). When the law is ordinary Poisson, each qualifying center has a unique atom before the horizon with probability tending to one. In the compound cases a pointed affine plane or a harmonic quadruple activates its three, two or six centers simultaneously when its last label arrives. A center has two different such atoms only if it supplies an extra completed pair, apart from the negligible identical-support ambiguity already included in (1). Hence those time processes converge to compound Poisson processes with the same deterministic multiplicities as the terminal laws. For each family the cumulative intensity for its underlying unmultiplied atoms is the constant in its witness mean times \(x^k\). Disjoint time intervals have independent Poisson increments before the multiplicity projection.

## Exact finite checks

Run **python3 conic_rank_marked_check.py**. It exhausts the relocation coupling on 66 possible target rank sets, for a total of 173,520 permutations and target pairs. It checks uniformity conditional on the target ranks, the disjoint no-creation property, and the averaging identity for an overlapping support.
