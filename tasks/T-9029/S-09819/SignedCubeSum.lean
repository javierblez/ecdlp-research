import Mathlib.Tactic

/-!
# T-9029: Signed Cube Sum Identity over Arbitrary Commutative Rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or syntax extensions) in namespace
`ECDLP.SignedCubeSum`.

Proves the signed cube sum identity
  `(x + y) ^ 3 + (x - y) ^ 3 = 2 * x * (x ^ 2 + 3 * y ^ 2)`
for all `x y : R` over any `[CommRing R]`, together with its expanded form,
companion signed cube difference identity, sign symmetries, scaling homogeneity,
factor divisibilities, and `ZMod n` specialization.
-/

namespace ECDLP.SignedCubeSum

/-- Primary theorem: signed cube sum identity over any commutative ring `R`. -/
theorem signed_cube_sum {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 3 + (x - y) ^ 3 = 2 * x * (x ^ 2 + 3 * y ^ 2) := by
  ring

/-- Expanded polynomial form of the signed cube sum identity. -/
theorem signed_cube_sum_expanded {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 3 + (x - y) ^ 3 = 2 * x ^ 3 + 6 * x * y ^ 2 := by
  ring

/-- Companion signed cube difference identity obtained by subtracting `(x - y)^3`. -/
theorem signed_cube_diff {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 3 - (x - y) ^ 3 = 2 * y * (3 * x ^ 2 + y ^ 2) := by
  ring

/-- Evenness in `y`: replacing `y` by `-y` leaves `(x + y)^3 + (x - y)^3` unchanged. -/
theorem signed_cube_sum_neg_right {R : Type*} [CommRing R] (x y : R) :
    (x + (-y)) ^ 3 + (x - (-y)) ^ 3 = 2 * x * (x ^ 2 + 3 * y ^ 2) := by
  ring

/-- Oddness in `x`: replacing `x` by `-x` negates `(x + y)^3 + (x - y)^3`. -/
theorem signed_cube_sum_neg_left {R : Type*} [CommRing R] (x y : R) :
    ((-x) + y) ^ 3 + ((-x) - y) ^ 3 = -(2 * x * (x ^ 2 + 3 * y ^ 2)) := by
  ring

/-- Degree-3 scaling homogeneity under `(c * x, c * y)`. -/
theorem signed_cube_sum_scale {R : Type*} [CommRing R] (c x y : R) :
    (c * x + c * y) ^ 3 + (c * x - c * y) ^ 3 =
      c ^ 3 * (2 * x * (x ^ 2 + 3 * y ^ 2)) := by
  ring

/-- Factor divisibilities: both `2 * x` and `x ^ 2 + 3 * y ^ 2` divide `(x + y)^3 + (x - y)^3`. -/
theorem signed_cube_sum_dvd {R : Type*} [CommRing R] (x y : R) :
    (2 * x ∣ (x + y) ^ 3 + (x - y) ^ 3) ∧
      (x ^ 2 + 3 * y ^ 2 ∣ (x + y) ^ 3 + (x - y) ^ 3) := by
  constructor
  · exact ⟨x ^ 2 + 3 * y ^ 2, signed_cube_sum x y⟩
  · refine ⟨2 * x, ?_⟩
    rw [signed_cube_sum]
    ring

/-- Modular specialization over `ZMod n` for arbitrary `n : ℕ`. -/
theorem signed_cube_sum_zmod (n : ℕ) (x y : ZMod n) :
    (x + y) ^ 3 + (x - y) ^ 3 = 2 * x * (x ^ 2 + 3 * y ^ 2) :=
  signed_cube_sum x y

end ECDLP.SignedCubeSum
