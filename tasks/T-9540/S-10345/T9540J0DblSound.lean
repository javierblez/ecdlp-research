import Mathlib.Tactic

/-!
# T-9540 (R975-2): Inversion-free a = 0 Jacobian doubling soundness on Y^2 = X^3 + b*Z^6

Standalone zero-sorry Lean 4 + Mathlib formalization in namespace `ECDLP.R975`,
over any commutative ring R ([CommRing R]).

Definitions (from the task):
- OnJacJ0 b X Y Z : Y^2 = X^3 + b*Z^6
- jacDblX X Y = 9*X^4 - 8*X*Y^2
- jacDblY X Y = 3*X^2*(4*X*Y^2 - jacDblX X Y) - 8*Y^4
- jacDblZ Y Z = 2*Y*Z

The H2 contract: if OnJacJ0 b X Y Z then
OnJacJ0 b (jacDblX X Y) (jacDblY X Y) (jacDblZ Y Z).

Proof outline: the Jacobian doubling outputs satisfy the curve equation
Y3^2 = X3^3 + b*Z3^6 up to the exact residual
Y3^2 - (X3^3 + b*Z3^6) = 64*Y^6*(Y^2 - X^3 - b*Z^6),
which vanishes under the curve hypothesis Y^2 = X^3 + b*Z^6.
-/

namespace ECDLP.R975

/-- OnJacJ0 b X Y Z : the a = 0 Jacobian curve membership `Y^2 = X^3 + b*Z^6`. -/
def OnJacJ0 {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y^2 = X^3 + b*Z^6

/-- Inversion-free a = 0 Jacobian doubling output X: `jacDblX X Y = 9*X^4 - 8*X*Y^2`. -/
def jacDblX {R : Type*} [CommRing R] (X Y : R) : R :=
  9*X^4 - 8*X*Y^2

/-- Inversion-free a = 0 Jacobian doubling output Y: `jacDblY X Y = 3*X^2*(4*X*Y^2 - jacDblX X Y) - 8*Y^4`. -/
def jacDblY {R : Type*} [CommRing R] (X Y : R) : R :=
  3*X^2*(4*X*Y^2 - jacDblX X Y) - 8*Y^4

/-- Inversion-free a = 0 Jacobian doubling output Z: `jacDblZ Y Z = 2*Y*Z`. -/
def jacDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2*Y*Z

/-- Unconditional polynomial identity of the a = 0 Jacobian doubling formulas:
`(jacDblY X Y)^2 - ((jacDblX X Y)^3 + b*(jacDblZ Y Z)^6)`
equals `64*Y^6*(Y^2 - X^3 - b*Z^6)`. -/
theorem jacDbl_closure_uncond {R : Type*} [CommRing R] (X Y Z b : R) :
    (jacDblY X Y)^2 - ((jacDblX X Y)^3 + b * (jacDblZ Y Z)^6) =
      64 * Y^6 * (Y^2 - X^3 - b*Z^6) := by
  simp only [jacDblX, jacDblY, jacDblZ]
  ring

/-- H2 contract: over any [CommRing R], if `Y^2 = X^3 + b*Z^6` then
`(jacDblY X Y)^2 = (jacDblX X Y)^3 + b*(jacDblZ Y Z)^6`. -/
theorem jacDbl_curve_closure {R : Type*} [CommRing R] (b X Y Z : R) (h : Y^2 = X^3 + b*Z^6) :
    (jacDblY X Y)^2 = (jacDblX X Y)^3 + b * (jacDblZ Y Z)^6 := by
  have hdiff : (jacDblY X Y)^2 - ((jacDblX X Y)^3 + b * (jacDblZ Y Z)^6) =
      64 * Y^6 * (Y^2 - X^3 - b*Z^6) := by
    simp only [jacDblX, jacDblY, jacDblZ]
    ring
  linear_combination hdiff + 64 * Y ^ 6 * h

/-- H2 as stated in the task: if OnJacJ0 b X Y Z then
OnJacJ0 b (jacDblX X Y) (jacDblY X Y) (jacDblZ Y Z). -/
theorem H2 {R : Type*} [CommRing R] (b X Y Z : R) (h : OnJacJ0 b X Y Z) :
    OnJacJ0 b (jacDblX X Y) (jacDblY X Y) (jacDblZ Y Z) := by
  unfold OnJacJ0 at h ⊢
  exact jacDbl_curve_closure b X Y Z h

end ECDLP.R975
