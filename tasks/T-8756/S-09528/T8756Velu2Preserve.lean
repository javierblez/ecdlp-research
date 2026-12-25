import Mathlib.Tactic

/-!
# T-8756 (`ECDLP.R411J0.H2`): cleared-denominator Velu 2-isogeny preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R411J0`.
-/

namespace ECDLP.R411J0

/-- Auxiliary translation coordinate `t = x + c`. -/
def veluT {R : Type*} [CommRing R] (x c : R) : R := x + c

/-- Velu 2-isogeny x numerator `X_N`. -/
def veluXN {R : Type*} [CommRing R] (x c : R) : R :=
  x ^ 2 + c * x + 3 * c ^ 2

/-- Velu 2-isogeny y denominator `Y_N`. -/
def veluYN {R : Type*} [CommRing R] (x c : R) : R :=
  x ^ 2 + 2 * c * x - 2 * c ^ 2

/-- Cleared-denominator preservation identity. -/
theorem velu2_preservation_cleared {R : Type*} [CommRing R] (x c : R) :
    (x ^ 2 - c * x + c ^ 2) * (veluYN x c) ^ 2 =
      (veluXN x c) ^ 3 -
        15 * c ^ 2 * (veluXN x c) * (veluT x c) ^ 2 +
        22 * c ^ 3 * (veluT x c) ^ 3 := by
  unfold veluT veluXN veluYN
  ring

/-- On the source curve `y^2 = x^3 + c^3`, multiplying by `t = x + c`
gives the second cleared-denominator identity. -/
theorem velu2_preservation_curve {R : Type*} [CommRing R] (x c y : R)
    (hcurve : y ^ 2 = x ^ 3 + c ^ 3) :
    y ^ 2 * (veluYN x c) ^ 2 =
      veluT x c * ((veluXN x c) ^ 3 -
        15 * c ^ 2 * (veluXN x c) * (veluT x c) ^ 2 +
        22 * c ^ 3 * (veluT x c) ^ 3) := by
  have hfactor : y ^ 2 = veluT x c * (x ^ 2 - c * x + c ^ 2) := by
    unfold veluT
    rw [hcurve]
    ring
  rw [hfactor, ← velu2_preservation_cleared x c]
  ring

/-- **T-8756 target theorem `ECDLP.R411J0.H2`**. -/
theorem H2 {R : Type*} [CommRing R] (x c y : R)
    (hcurve : y ^ 2 = x ^ 3 + c ^ 3) :
    (x ^ 2 - c * x + c ^ 2) * (veluYN x c) ^ 2 =
        (veluXN x c) ^ 3 -
          15 * c ^ 2 * (veluXN x c) * (veluT x c) ^ 2 +
          22 * c ^ 3 * (veluT x c) ^ 3 ∧
      y ^ 2 * (veluYN x c) ^ 2 =
        veluT x c * ((veluXN x c) ^ 3 -
          15 * c ^ 2 * (veluXN x c) * (veluT x c) ^ 2 +
          22 * c ^ 3 * (veluT x c) ^ 3) := by
  exact ⟨velu2_preservation_cleared x c,
    velu2_preservation_curve x c y hcurve⟩

end ECDLP.R411J0
