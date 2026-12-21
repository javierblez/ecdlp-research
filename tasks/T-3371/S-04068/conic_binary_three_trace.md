# Exact affine divisor sums for three binary centers

Let \(q=2^m\) and \(D_j=[j\mid m]\). In the binary divisor catalogue, the different-deletion shared-edge chart has 28 curves whose generic total is three; the different-deletion long-path chart has 32. Write \(T_2(m),T_1(m),U(m)\) for the respective Frobenius power sums of the reciprocal roots of
\[
 L_2(t)=1+2t+2t^2,\quad L_1(t)=1+t+2t^2,\quad
 L_G(t)=1+3t+5t^2+6t^3+4t^4.
\]
The sums of the **full affine point counts** are exactly
\[
\begin{aligned}
 S_3(m)&=(25+6D_2)q-22-18D_2-6D_3-6T_2(m),\\
 L_3(m)&=(30+4D_2)q-2-36D_2-12D_3-6T_2(m)-3T_1(m)-2U(m).
\end{aligned}
\]
These formulas count an intersection point separately on every curve through it. The chart incidence calculation can then apply its finite intersection corrections. The functions \(T_1,T_2\) obey \(T_j(0)=2,T_j(1)=-j\) and \(T_j(m)=-jT_j(m-1)-2T_j(m-2)\). The initial values of \(U\) are \(4,-3,-1,0\); for \(m\ge4\), \(U(m)=-3U(m-1)-5U(m-2)-6U(m-3)-4U(m-4)\).

## Curve types

The indices below start at zero in the corresponding chart's full list of curves in **conic_binary_divisors.json**. Curves splitting over \(\mathbf F_4\) have two rational geometric components; their finite intersection points are accounted for in the affine counts.

| Model | Shared-edge indices | Long-path indices |
|---|---|---|
| Conjugate rational components | 1, 12, 13 | 0, 15 |
| Elliptic with \(L_2\) | 7, 9, 28, 30, 33, 37 | 11, 16, 25, 27, 33, 36 |
| Elliptic with \(L_1\) | | 13, 29, 40 |
| Genus two with \(L_G\) | | 26, 39 |
| Geometrically rational | Remaining 19 divisors | Remaining 19 divisors |

The two genus-two models are isomorphic over \(\mathbf F_2\). Their Artin–Schreier right sides are respectively
\[
 \frac{x+x^2}{1+x+x^3},\qquad \frac{x+x^2}{1+x^2+x^3};
\]
the substitution \(x\mapsto 1/x\) interchanges them. The denominator is a separable irreducible cubic. The three geometric simple poles give genus two by Riemann–Hurwitz. Direct fiber counts on the smooth models give six points over both \(\mathbf F_2\) and \(\mathbf F_4\). Thus the first two traces are \(-3,-1\), yielding \(L_G\) by the functional equation. The elliptic models with \(L_2,L_1\) have respectively five and four points over \(\mathbf F_2\).

## Birational and affine-fiber certificate

For each curve the script applies an invertible affine change of coordinates over \(\mathbf F_2\). On the two-dimensional torus it applies a monomial coordinate change with exponent matrix in \(\mathrm{GL}_2(\mathbf Z)\). Multiplication by a Laurent monomial puts all polynomial exponents in the nonnegative quadrant. The script retains a result having degree one or two in \(y\). For long-path divisor 39 an initial monomial change \(a=xy,b=y\), followed by cancellation of the common \(y\)-power on the torus, precedes the general search. The difference between the two numbers of affine axis points is added explicitly.

For a transformed equation \(A(x)y^2+B(x)y+C(x)=0\), a linear equation or a purely inseparable quadratic has one point above every \(x\) outside finitely many fibers. In the separable quadratic case, \(v=Ay/B+H/B\) gives
\[
 v^2+v=\frac{AC+H^2+HB}{B^2}.
\]
The certificate searches over \(H\in\mathbf F_2[x]\), cancels common factors of numerator and denominator, and checks that every pole of the resulting function has odd order. A constant right side has two geometric components, both rational, defined over \(\mathbf F_2\) or \(\mathbf F_4\) according to its absolute trace. Otherwise the geometric genus is
\[
 g=-1+\tfrac12\sum_P\deg(P)(1+\operatorname{poleord}_P).
\]
Each pole contributes one point over every extension containing its residue field. Each regular fiber has two points precisely when its right side has zero absolute trace. These facts give the point counts over the first \(g\) extensions and determine all coefficients of the smooth model's Frobenius polynomial by Newton's identities and the functional equation.

To pass from the smooth model to the original affine curve, add the points on the two removed coordinate axes, counting their common origin once. For the torus projection correct the fibers over \(x=0,\infty\), the roots of \(ABC\) (using only the nonzero factors), and the poles of the reduced right side. At each finite exceptional point of degree \(d\), the quadratic equation is evaluated over its residue field; its positive-\(y\) condition is \(y\ne0\). If its discrepancy from the smooth fiber is \(s\) over an odd relative extension and \(t\) over an even relative extension, the point's total contribution is \(d\,sD_d+d(t-s)D_{2d}\). Infinity is treated over \(\mathbf F_2\). This establishes the affine corrections for every extension degree.

Run **python work/conic_binary_three_trace.py --models** to reproduce the per-curve certificates. The program regenerates each substitution directly from the source equation and records \(A,B,C,H\), the reduced rational function, the component fields, the affine corrections and the smooth Frobenius polynomial. Polynomial coefficients over \(\mathbf F_2\) are encoded by bits (for example 11 denotes \(1+x+x^3\)); the tuple of fiber coefficients is ordered \(C,B,A\). Direct enumeration verified all 60 original affine equations for every \(m=1,\ldots,8\), giving 480 curve/field checks. For \(m=1,2,3,4,8\) the two resulting chart sums are respectively \((40,79),(84,109),(148,187),(504,537),(7704,8601)\).
