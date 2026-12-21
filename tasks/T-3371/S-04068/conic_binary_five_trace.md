# Elliptic correction for exactly five concurrence centers

Let \(q=2^m\) and let \(X\) count distinct centers supplied by three chords of a uniform seven-point subset of the rational conic. For \(m\to\infty\),
\[
 \Pr(X=5)=\frac{1764}{q^3}
 -\frac{504}{q^4}\bigl((-1+i)^m+(-1-i)^m\bigr)+O(q^{-4}).
\]
Consequently \(q^{7/2}(\Pr(X=5)-1764q^{-3})\to-1008\) along \(m\equiv0\pmod8\), and tends to \(+1008\) along \(m\equiv4\pmod8\). The error bound \(O(q^{-7/2})\) in the seven-set distribution is sharp.

## The nine divisor models

In the binary chart catalogue no generic chart profile has total five. All nine admissible divisors of total five are geometrically irreducible, with generic sorted profile \(0011111\). Four come from the different-deletion shared-edge chart (S), of marking multiplicity four. Five come from the different-deletion long-path chart (L), of marking multiplicity two. Intersections between different curves and exclusions contain only a bounded number of points over the algebraic closure, since the finite catalogue is fixed. Other total-five profiles, if present at individual intersections, affect counts by \(O(1)\).

Write a divisor quadratic in \(a\) as \(A(b)a^2+B(b)a+C(b)=0\), set \(y=Aa/B\), and write \(x=(b+1)^{-1}\). In this coordinate \(y^2+y=AC/B^2\). The shift \(h\) in the table gives \((y+h)^2+(y+h)\) as the indicated right side. Each transformation is birational over \(\mathbf F_2\), as both \(a\mapsto y+h\) and \(b\mapsto x\) are invertible on a dense open subset. Put \(\delta=[2\mid m]\) and \(t_m=(-1+i)^m+(-1-i)^m\).

| Chart | Divisor equation | \(h\) | Reduced right side or parametrization | Affine point count |
|---|---|---|---|---:|
| S | \(1+b+ab=0\) | | \(a=1+1/b\) | \(q-1\) |
| S | \(1+a+ab=0\) | | \(a=1/(b+1)\) | \(q-1\) |
| S | \(1+ab+ab^2+a^2b=0\) | \(x\) | \(1/b\) | \(q-1-2\delta\) |
| S | \(b+a+ab+a^2b^2=0\) | \(x\) | \(b\) | \(q-2\delta\) |
| L | \(1+a+b=0\) | | \(a=1+b\) | \(q\) |
| L | \(b+ab+ab^2+a^2=0\) | \(x\) | \(1/b\) | \(q-2\delta\) |
| L | \(b^2+(b+1)^3a+a^2=0\) | \(x^3+x^2+x\) | \(x^3+x\) | \(q-t_m-1\) |
| L | \(b^3+(b+1)^2a+a^2=0\) | \(x^2\) | \(x^3+x\) | \(q-t_m-1\) |
| L | \(b^4+(b+1)^2a+a^2=0\) | \(x^2+x\) | \(1+x\) | \(q+1-2\delta\) |

The reduced right sides \(1/b,b,1+x\) are degree-one functions, giving rational parametrizations by \(y+h\). For the two remaining curves the smooth projective model is \(E:Y^2+Y=x^3+x\). Its projective closure is nonsingular: the affine derivative with respect to \(Y\) is one, and at its unique point at infinity \([0:1:0]\) the \(Z\)-derivative is one. Thus \(E\) has genus one. Both \(x=0\) and \(x=1\) give two rational points over \(\mathbf F_2\), so \(\#E(\mathbf F_2)=5\) and the Frobenius polynomial is \(T^2+2T+2\). In particular \(\#E(\mathbf F_{2^m})=q+1-t_m\).

For the affine counts, omit poles of the substitutions and count the original equations directly at these fibers. On either elliptic curve the regular open fibers have \(x\ne0\), removing two affine points with \(x=0\) from \(E\); the original fiber \(b=1\) has one point. For the rational models one uses that \(Y^2+Y=0\) has two solutions and \(Y^2+Y=1\) has \(2\delta\) solutions.

## From curve counts to the probability

Summing the affine point counts in the shared chart gives \(4q-3-4\delta\); the long chart gives \(5q-1-4\delta-2t_m\). Off all pairwise intersections these counts coincide with the corresponding marked chart counts, including every point of total five. After the finite intersection corrections, the weighted sum of chart points is therefore
\[
 \frac{4q+O(1)}4+\frac{5q-2t_m+O(1)}2=\frac{7q}2-t_m+O(1).
\]
The number of unmarked seven-sets is this sum times \(|\mathrm{PGL}_2(\mathbf F_q)|/\binom52\). Division by \(\binom{q+1}7\) gives the displayed probability, since \(|\mathrm{PGL}_2(\mathbf F_q)|/\binom{q+1}7=5040q^{-4}(1+O(q^{-1}))\). All finite corrections and denominator expansion contribute at most \(O(q^{-4})\). More precisely \(t_m=2\sqrt q\cos(3\pi m/4)\), so the entire \(q^{-7/2}\) coefficient is \(-1008\cos(3\pi m/4)\).

Run **python work/conic_binary_five_trace.py** to certify the Artin–Schreier identities in \(\mathbf F_2(b)\) from the nine catalogue equations and compare the affine counts with direct enumeration for all \(1\le m\le8\). This checks 72 curve/field combinations and the projective elliptic trace in each field.
