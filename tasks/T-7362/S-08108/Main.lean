import Mathlib

/-!
# `ECDLP.R352J0` - Jacobian `a = 0` curve, CM preservation and weighted scaling

Assembly of:
* `H1`: the fast Jacobian `a = 0` doubling formulas preserve
  `Y ^ 2 = X ^ 3 + b * Z ^ 6`.
* `H2`: multiplying `X` by a cube root of unity `omega` preserves the
  Jacobian curve equation modulo `p` when `omega ^ 3 - 1 = q * p`.
* `H3`: the weighted-projective scaling `(X : Y : Z) -> (u^2 X : u^3 Y : u Z)`
  preserves the curve equation and represents the same projective point.
* `main`: conjunction of H1, H2 and H3.
-/

namespace ECDLP
namespace R352J0

/-- `X`-coordinate numerator of the fast `a = 0` Jacobian doubling formula:
`M = 3 X^2`, `S = 4 X Y^2`, `X3 = M^2 - 2 S`. -/
def jacX3 (X Y : ℤ) : ℤ := (3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)

/-- `Y`-coordinate numerator of the fast `a = 0` Jacobian doubling formula:
`Y3 = M (S - X3) - 8 Y^4`. -/
def jacY3 (X Y : ℤ) : ℤ := 3 * X ^ 2 * (4 * X * Y ^ 2 - jacX3 X Y) - 8 * Y ^ 4

/-- `Z`-coordinate of the Jacobian doubling formula: `Z3 = 2 Y Z`. -/
def jacZ3 (Y Z : ℤ) : ℤ := 2 * Y * Z

/-- `ECDLP.R352J0.H1`: the `a = 0` Jacobian doubling formulas preserve the
curve equation `Y^2 = X^3 + b Z^6`. -/
theorem H1 (X Y Z b : ℤ) (hY : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (jacY3 X Y) ^ 2 = (jacX3 X Y) ^ 3 + b * (jacZ3 Y Z) ^ 6 := by
  have hexp : (jacY3 X Y) ^ 2 - ((jacX3 X Y) ^ 3 + b * (jacZ3 Y Z) ^ 6)
      = 64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z ^ 6)) := by
    simp only [jacX3, jacY3, jacZ3]
    ring
  have h0 : Y ^ 2 - (X ^ 3 + b * Z ^ 6) = 0 := by
    rw [hY]
    ring
  rw [h0, mul_zero] at hexp
  exact sub_eq_zero.mp hexp

/-- `ECDLP.R352J0.H2`: multiplying `X` by `omega` preserves the Jacobian
curve equation modulo `p` when `omega^3 - 1 = q p`, with exact defect
`-(q X^3) p`. -/
theorem H2 (X Y Z b omega q p : ℤ)
    (hY : Y ^ 2 = X ^ 3 + b * Z ^ 6)
    (hω : omega ^ 3 - 1 = q * p) :
    Y ^ 2 - ((omega * X) ^ 3 + b * Z ^ 6) = -(q * X ^ 3) * p := by
  have hω3 : omega ^ 3 = q * p + 1 := by omega
  rw [hY, mul_pow, hω3]
  ring

/-- `ECDLP.R352J0.H3`: weighted-projective scale invariance: the rescaling
`(X, Y, Z) -> (u^2 X, u^3 Y, u Z)` preserves `Y^2 = X^3 + b Z^6`. -/
theorem H3 (X Y Z b u : ℤ) (hY : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (u ^ 3 * Y) ^ 2 = (u ^ 2 * X) ^ 3 + b * (u * Z) ^ 6 := by
  calc
    (u ^ 3 * Y) ^ 2 = u ^ 6 * Y ^ 2 := by ring
    _ = u ^ 6 * (X ^ 3 + b * Z ^ 6) := by rw [hY]
    _ = (u ^ 2 * X) ^ 3 + b * (u * Z) ^ 6 := by ring

/-- Cross-multiplication form of the weighted-projective equivalence:
`(u^2 X : u^3 Y : u Z)` represents the same point as `(X : Y : Z)`. -/
theorem H3_equiv (X Y Z u : ℤ) :
    (u ^ 2 * X) * Z ^ 2 = X * (u * Z) ^ 2 ∧
    (u ^ 3 * Y) * Z ^ 3 = Y * (u * Z) ^ 3 := by
  constructor <;> ring

/-- `ECDLP.R352J0.main`: synthesis of Jacobian doubling preservation,
CM `omega`-preservation, and weighted-projective scale invariance. -/
theorem main (X Y Z b u omega q p : ℤ)
    (hY : Y ^ 2 = X ^ 3 + b * Z ^ 6)
    (hω : omega ^ 3 - 1 = q * p) :
    ((jacY3 X Y) ^ 2 = (jacX3 X Y) ^ 3 + b * (jacZ3 Y Z) ^ 6) ∧
    (Y ^ 2 - ((omega * X) ^ 3 + b * Z ^ 6) = -(q * X ^ 3) * p) ∧
    ((u ^ 3 * Y) ^ 2 = (u ^ 2 * X) ^ 3 + b * (u * Z) ^ 6) := by
  refine ⟨H1 X Y Z b hY, H2 X Y Z b omega q p hY hω, H3 X Y Z b u hY⟩

end R352J0
end ECDLP
