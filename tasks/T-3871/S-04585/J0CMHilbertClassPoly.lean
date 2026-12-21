import Mathlib.Tactic

/-!
# Hilbert Class Polynomial `H_{-3}(X) = X`, `j = 0` Uniqueness, and Contrast with `j = 1728` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact `j`-invariant laws
behind the class-number-1 CM curve families `H_{-3}(X) = X` (`j = 0`) and
`H_{-4}(X) = X - 1728` (`j = 1728`, `T-0104`):

1. `jinv_zero_iff_a_zero`: for any admissible short Weierstrass curve
   (`Δ = -16*(4*a^3 + 27*b^2) ≠ 0`, `char ≠ 2, 3`),
   `j(a, b) = 1728 * (4*a^3) / (4*a^3 + 27*b^2) = 0 ↔ a = 0`!
2. `jinv_1728_iff_b_zero`: `j(a, b) = 1728 ↔ b = 0` (exact characterization
   of `H_{-4}(X) = X - 1728`!).
3. `jinv_scale_invariant`: under any curve isomorphism `(a, b) ↦ (u^4*a, u^6*b)`
   (`u ≠ 0`), `j(u^4*a, u^6*b) = j(a, b)` identically!
4. `jinv_sextic_family_all_zero`: every curve `E_b : y^2 = x^3 + b` (`b ≠ 0`)
   satisfies `j(0, b) = 0` (`H_{-3}(0) = 0`).
5. `jinv_j0_3iso_preserves_j0`: under Vélu's formula `A = a - 5*v`, when `a = 0`
   and `v = 3*(x^2 + (ω*x)^2 + (ω^2*x)^2) = 0`, the codomain curve satisfies `A = 0`,
   hence `j(A, B) = 0` (exact self-loop on the `j = 0` node of the 3-isogeny graph!).
6. `jinv_disc_j0_vs_j1728`: explicit discriminants `Δ(0, b) = -432*b^2` and
   `Δ(a, 0) = -64*a^3` (`-16*27 = -432`, `-16*4 = -64`).
-/

namespace J0CMHilbertClassPoly

/-- Short Weierstrass `j`-invariant `1728 * (4*a^3) / (4*a^3 + 27*b^2)`. -/
def jInv {F : Type*} [Field F] (a b : F) : F :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- **1. `j(a, b) = 0 ↔ a = 0`** (exact Hilbert class polynomial `H_{-3}(X) = X`). -/
theorem jinv_zero_iff_a_zero {F : Type*} [Field F] {a b : F}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h1728 : (1728 : F) ≠ 0) (h4 : (4 : F) ≠ 0) :
    jInv a b = 0 ↔ a = 0 := by
  unfold jInv
  rw [div_eq_zero_iff]
  simp only [hΔ, or_false]
  constructor
  · intro h
    have ha3 : a ^ 3 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h1728)).resolve_left h4
    exact eq_zero_of_pow_eq_zero ha3
  · rintro rfl; ring

/-- **2. `j(a, b) = 1728 ↔ b = 0`** (exact Hilbert class polynomial `H_{-4}(X) = X - 1728`). -/
theorem jinv_1728_iff_b_zero {F : Type*} [Field F] {a b : F}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h1728 : (1728 : F) ≠ 0) (h27 : (27 : F) ≠ 0) :
    jInv a b = 1728 ↔ b = 0 := by
  unfold jInv
  rw [div_eq_iff hΔ]
  constructor
  · intro h
    have hb2 : b ^ 2 = 0 := by
      have hmul : (1728 * 27 : F) * b ^ 2 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h1728 h27)
    exact sq_eq_zero_iff.mp hb2
  · rintro rfl; ring

/-- **3. Exact isomorphism invariance** `j(u^4*a, u^6*b) = j(a, b)`. -/
theorem jinv_scale_invariant {F : Type*} [Field F] {a b u : F}
    (hu : u ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jInv (u ^ 4 * a) (u ^ 6 * b) = jInv a b := by
  unfold jInv
  have hu12 : u ^ 12 ≠ 0 := pow_ne_zero 12 hu
  have hden : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 =
      u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hnum : 1728 * (4 * (u ^ 4 * a) ^ 3) = u ^ 12 * (1728 * (4 * a ^ 3)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hu12]

/-- **4. Entire `E_b : y^2 = x^3 + b` family satisfies `j = 0`**. -/
theorem jinv_sextic_family_all_zero {F : Type*} [Field F] (b : F) :
    jInv 0 b = 0 := by
  unfold jInv; simp

/-- **5. `j = 0` is a self-loop under the `ω`-orbit 3-isogeny** (`v = 0 ⇒ A = 0 ⇒ j = 0`). -/
theorem jinv_j0_3iso_preserves_j0 {F : Type*} [Field F] {ω x B : F}
    (hω : ω ^ 2 + ω + 1 = 0) :
    let v := 3 * x ^ 2 + 3 * (ω * x) ^ 2 + 3 * (ω ^ 2 * x) ^ 2
    jInv (0 - 5 * v) B = 0 := by
  dsimp only
  have hv : 3 * x ^ 2 + 3 * (ω * x) ^ 2 + 3 * (ω ^ 2 * x) ^ 2 = 0 := by
    linear_combination (3 * x ^ 2 * (ω ^ 2 - ω + 1)) * hω
  rw [hv]; simp [jInv]

/-- **6. Exact discriminants** for `j = 0` (`-432*b^2`) and `j = 1728` (`-64*a^3`). -/
theorem jinv_disc_j0_vs_j1728 {R : Type*} [CommRing R] (a b : R) :
    -16 * (4 * (0 : R) ^ 3 + 27 * b ^ 2) = -432 * b ^ 2 ∧
      -16 * (4 * a ^ 3 + 27 * (0 : R) ^ 2) = -64 * a ^ 3 := by
  constructor <;> ring

end J0CMHilbertClassPoly