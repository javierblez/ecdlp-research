import Mathlib.Tactic

/-!
# T-8872: Sophie Germain Quartic Factorization over Commutative Rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax).

Proves over any commutative ring `{R : Type*} [CommRing R]`:
1. `sophie_germain`: `a^4 + 4*b^4 = (a^2 - 2*a*b + 2*b^2) * (a^2 + 2*a*b + 2*b^2)`.
2. `sophie_germain_diff_squares`: `a^4 + 4*b^4 = (a^2 + 2*b^2)^2 - (2*a*b)^2`.
3. `sophie_germain_completed_squares`:
   `a^4 + 4*b^4 = ((a - b)^2 + b^2) * ((a + b)^2 + b^2)`.
4. `sophie_germain_neg_b` & `sophie_germain_scale`: sign-flip symmetry and
   degree-4 scaling homogeneity.
5. `sophie_germain_univariate`: `a^4 + 4 = (a^2 - 2*a + 2) * (a^2 + 2*a + 2)`.
6. `sophie_germain_dvd`: both quadratic factors divide `a^4 + 4*b^4`.
7. `sophie_germain_int_factors_gt_one`: for integers `a >= 2`, both factors of
   `a^4 + 4` strictly exceed `1` (so `a^4 + 4` is composite for all `a >= 2`).
8. `sophie_germain_zmod`: specialization to `ZMod p`.
-/

namespace SophieGermain

/-- Primary Sophie Germain identity over any commutative ring `R`:
`a^4 + 4*b^4 = (a^2 - 2*a*b + 2*b^2) * (a^2 + 2*a*b + 2*b^2)`. -/
theorem sophie_germain {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 =
      (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) := by
  ring

/-- Difference-of-squares form of the Sophie Germain identity. -/
theorem sophie_germain_diff_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2) ^ 2 - (2 * a * b) ^ 2 := by
  ring

/-- Completed-squares form showing each quadratic factor as a sum of two squares. -/
theorem sophie_germain_completed_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * b ^ 4 = ((a - b) ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := by
  ring

/-- Factor-level completed-square identities. -/
theorem factor_completed_squares {R : Type*} [CommRing R] (a b : R) :
    (a ^ 2 - 2 * a * b + 2 * b ^ 2 = (a - b) ^ 2 + b ^ 2) ∧
      (a ^ 2 + 2 * a * b + 2 * b ^ 2 = (a + b) ^ 2 + b ^ 2) := by
  constructor <;> ring

/-- Negating `b` swaps the two quadratic factors and leaves `a^4 + 4*b^4` invariant. -/
theorem sophie_germain_neg_b {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 + 4 * (-b) ^ 4 =
      (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 - 2 * a * b + 2 * b ^ 2) := by
  ring

/-- Degree-4 scaling homogeneity of the Sophie Germain factorization. -/
theorem sophie_germain_scale {R : Type*} [CommRing R] (c a b : R) :
    (c * a) ^ 4 + 4 * (c * b) ^ 4 =
      c ^ 4 * ((a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2)) := by
  ring

/-- Univariate specialization `b = 1`: `a^4 + 4 = (a^2 - 2*a + 2) * (a^2 + 2*a + 2)`. -/
theorem sophie_germain_univariate {R : Type*} [CommRing R] (a : R) :
    a ^ 4 + 4 = (a ^ 2 - 2 * a + 2) * (a ^ 2 + 2 * a + 2) := by
  ring

/-- Both quadratic factors divide `a^4 + 4*b^4` over any commutative ring `R`. -/
theorem sophie_germain_dvd {R : Type*} [CommRing R] (a b : R) :
    (a ^ 2 - 2 * a * b + 2 * b ^ 2 ∣ a ^ 4 + 4 * b ^ 4) ∧
      (a ^ 2 + 2 * a * b + 2 * b ^ 2 ∣ a ^ 4 + 4 * b ^ 4) := by
  refine ⟨⟨a ^ 2 + 2 * a * b + 2 * b ^ 2, sophie_germain a b⟩,
    ⟨a ^ 2 - 2 * a * b + 2 * b ^ 2, ?_⟩⟩
  ring

/-- Over `Int`, for `a >= 2`, both factors of `a^4 + 4` strictly exceed `1`. -/
theorem sophie_germain_int_factors_gt_one (a : Int) (ha : 2 ≤ a) :
    1 < a ^ 2 - 2 * a + 2 ∧ 1 < a ^ 2 + 2 * a + 2 := by
  have h1 : (a - 1) ^ 2 ≥ 1 := by nlinarith
  have h2 : (a + 1) ^ 2 ≥ 9 := by nlinarith
  constructor <;> linarith

/-- Specialization to modular arithmetic rings `ZMod n`. -/
theorem sophie_germain_zmod (n : Nat) (a b : ZMod n) :
    a ^ 4 + 4 * b ^ 4 =
      (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) :=
  sophie_germain a b

end SophieGermain
