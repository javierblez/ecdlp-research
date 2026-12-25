import Mathlib.Tactic

/-!
# T-8791 (`ECDLP.R381.H2`): dbl-2007-bl Jacobian doubling preservation and NIST a=-3 optimization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R381`.
-/

namespace ECDLP.R381

/-- Jacobian projective curve equation `Y^2 = X^3 + a X Z^4 + b Z^6`. -/
def jacEq {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- `XX = X1^2`. -/
def dblXX {R : Type*} [CommRing R] (X : R) : R := X ^ 2

/-- `YY = Y1^2`. -/
def dblYY {R : Type*} [CommRing R] (Y : R) : R := Y ^ 2

/-- `YYYY = YY^2`. -/
def dblYYYY {R : Type*} [CommRing R] (Y : R) : R := (Y ^ 2) ^ 2

/-- `ZZ = Z1^2`. -/
def dblZZ {R : Type*} [CommRing R] (Z : R) : R := Z ^ 2

/-- `S = 2*((X1+YY)^2 - XX - YYYY)`. -/
def dblS {R : Type*} [CommRing R] (X Y : R) : R :=
  2 * ((X + Y ^ 2) ^ 2 - X ^ 2 - (Y ^ 2) ^ 2)

/-- `M = 3*XX + a*ZZ^2`. -/
def dblM {R : Type*} [CommRing R] (a X Z : R) : R :=
  3 * X ^ 2 + a * (Z ^ 2) ^ 2

/-- `T = M^2 - 2*S`. -/
def dblT {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  (dblM a X Z) ^ 2 - 2 * dblS X Y

/-- `dbl-2007-bl` x-coordinate `X3 = T`. -/
def dblX3 {R : Type*} [CommRing R] (a X Y Z : R) : R := dblT a X Y Z

/-- `dbl-2007-bl` y-coordinate `Y3 = M*(S-T) - 8*YYYY`. -/
def dblY3 {R : Type*} [CommRing R] (a X Y Z : R) : R :=
  dblM a X Z * (dblS X Y - dblT a X Y Z) - 8 * dblYYYY Y

/-- `dbl-2007-bl` z-coordinate `Z3 = (Y1+Z1)^2 - YY - ZZ`. -/
def dblZ3 {R : Type*} [CommRing R] (Y Z : R) : R :=
  (Y + Z) ^ 2 - Y ^ 2 - Z ^ 2

/-- `dbl-2007-bl` preserves the Jacobian curve equation over any
commutative ring. -/
theorem dbl2007_preserves {R : Type*} [CommRing R]
    (a b X Y Z : R) (h : jacEq a b X Y Z) :
    jacEq a b (dblX3 a X Y Z) (dblY3 a X Y Z) (dblZ3 Y Z) := by
  unfold jacEq at *
  simp only [dblX3, dblY3, dblZ3, dblT, dblM, dblS, dblYYYY]
  linear_combination 64 * Y ^ 6 * h

/-- NIST `a = -3` optimization: `M = 3*(X - Z^2)*(X + Z^2)`. -/
theorem dblM_nist_a_eq_neg3 {R : Type*} [CommRing R] (X Z : R) :
    dblM (-3) X Z = 3 * (X - Z ^ 2) * (X + Z ^ 2) := by
  unfold dblM
  ring

/-- **T-8791 target theorem `ECDLP.R381.H2`**. -/
theorem H2 {R : Type*} [CommRing R] (a b X Y Z : R)
    (h : jacEq a b X Y Z) :
    jacEq a b (dblX3 a X Y Z) (dblY3 a X Y Z) (dblZ3 Y Z) ∧
      dblM (-3) X Z = 3 * (X - Z ^ 2) * (X + Z ^ 2) :=
  ⟨dbl2007_preserves a b X Y Z h, dblM_nist_a_eq_neg3 X Z⟩

end ECDLP.R381
