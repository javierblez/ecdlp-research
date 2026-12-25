import Mathlib.Tactic

/-!
# T-9448 (`ECDLP.R1072.H2`): Inversion-Free Jacobian Doubling Soundness over any CommRing

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1072` (Wave R1072 on `T-0001`):
1. Intermediate Jacobian doubling quantities `S = 4 * X * Y^2`, `M = 3 * X^2 + a * Z^4`,
   `X3 = M^2 - 2*S`, `Y3 = M*(S - X3) - 8*Y^4`, `Z3 = 2*Y*Z`.
2. Unconditional `[CommRing R]` Jacobian doubling closure
   `Y3^2 = X3^3 + a*X3*Z3^4 + b*Z3^6` under the curve equation
   `Y^2 = X^3 + a*X*Z^4 + b*Z^6`.
3. Exact reduction contract `ECDLP.R1072.H2`.
-/

namespace ECDLP.R1072

/-- Intermediate `S = 4 * X * Y^2` in Jacobian doubling. -/
def jacDblS {R : Type*} [CommRing R] (X Y : R) : R :=
  4 * X * Y ^ 2

/-- Intermediate `M = 3 * X^2 + a * Z^4` in Jacobian doubling. -/
def jacDblM {R : Type*} [CommRing R] (a X Z : R) : R :=
  3 * X ^ 2 + a * Z ^ 4

/-- Output `X3 = M^2 - 2 * S` in Jacobian doubling. -/
def jacDblX {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  jacDblM a X Z ^ 2 - 2 * jacDblS X Y

/-- Output `Y3 = M * (S - X3) - 8 * Y^4` in Jacobian doubling. -/
def jacDblY {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  jacDblM a X Z * (jacDblS X Y - jacDblX a X Y Z) - 8 * Y ^ 4

/-- Output `Z3 = 2 * Y * Z` in Jacobian doubling. -/
def jacDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2 * Y * Z

/-- Unconditional `[CommRing R]` Jacobian doubling closure: `Y3^2 = X3^3 + a*X3*Z3^4 + b*Z3^6`. -/
theorem jacDbl_curve_closure {R : Type*} [CommRing R] (a b X Y Z : R)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    jacDblY a X Y Z ^ 2 =
      jacDblX a X Y Z ^ 3 + a * jacDblX a X Y Z * jacDblZ Y Z ^ 4 + b * jacDblZ Y Z ^ 6 := by
  unfold jacDblY jacDblX jacDblZ jacDblS jacDblM
  have hdiff :
      ((3 * X ^ 2 + a * Z ^ 4) * (4 * X * Y ^ 2 - ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2 -
      (((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
        a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        b * (2 * Y * Z) ^ 6) =
      64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)) := by
    ring
  linear_combination hdiff + 64 * Y ^ 6 * hJ
/-- Exact reduction contract `ECDLP.R1072.H2`: over any `[CommRing R]`, given
`Y^2 = X^3 + a*X*Z^4 + b*Z^6`, the Jacobian doubling outputs defined by
`S = 4*X*Y^2`, `M = 3*X^2 + a*Z^4`, `X3 = M^2 - 2*S`, `Y3 = M*(S - X3) - 8*Y^4`,
`Z3 = 2*Y*Z` satisfy `Y3^2 = X3^3 + a*X3*Z3^4 + b*Z3^6`. -/
theorem H2 {R : Type*} [CommRing R] (a b X Y Z : R)
    (hJ : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    let S := 4 * X * Y ^ 2
    let M := 3 * X ^ 2 + a * Z ^ 4
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * Y ^ 4
    let Z3 := 2 * Y * Z
    Y3 ^ 2 = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
  simpa [jacDblX, jacDblY, jacDblZ, jacDblS, jacDblM] using
    jacDbl_curve_closure a b X Y Z hJ

end ECDLP.R1072
