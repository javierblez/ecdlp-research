import Mathlib

open WeierstrassCurve

/-!
# T-7687: Short Weierstrass b-Invariants, Discriminant, c4, and j-Invariant Formulas

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of the standard Weierstrass invariants for short Weierstrass curves
`W = shortCurve R a b : y^2 = x^3 + a * x + b`:

1. Over any `[CommRing R]`:
   - `shortCurve_b₂`: `W.b₂ = 0`
   - `shortCurve_b₄`: `W.b₄ = 2 * a`
   - `shortCurve_b₆`: `W.b₆ = 4 * b`
   - `shortCurve_b₈`: `W.b₈ = -a ^ 2`
   - `shortCurve_c₄`: `W.c₄ = -48 * a`
   - `shortCurve_c₆`: `W.c₆ = -864 * b`
   - `shortCurve_Δ`: `W.Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2)`
2. Over any `[Field F]` with `[(shortCurve F a b).IsElliptic]`:
   - `shortCurve_j`: `(shortCurve F a b).j = 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)`
   - `shortCurve_j_zero`: `(shortCurve F 0 b).j = 0` (for `y^2 = x^3 + b`, `IsElliptic`)
   - `shortCurve_j_1728`: `(shortCurve F a 0).j = 1728` (for `y^2 = x^3 + a * x`, `IsElliptic`)
   - `shortCurve_j_eq_zero_iff` & `shortCurve_j_eq_1728_iff` (under `(2 : F) ≠ 0` and `(3 : F) ≠ 0`).

Scope: pure algebraic curve invariant formalization; no named curves and no security/attack claim.
-/

namespace ECDLP.ShortWeierstrassInvariants

/-- Generic short Weierstrass curve `y^2 = x^3 + a * x + b` over a commutative ring `R`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

section CommRingInvariants

variable {R : Type*} [CommRing R] (a b : R)

theorem shortCurve_b₂ : (shortCurve R a b).b₂ = 0 := by
  simp [shortCurve, WeierstrassCurve.b₂]

theorem shortCurve_b₄ : (shortCurve R a b).b₄ = 2 * a := by
  simp [shortCurve, WeierstrassCurve.b₄]

theorem shortCurve_b₆ : (shortCurve R a b).b₆ = 4 * b := by
  simp [shortCurve, WeierstrassCurve.b₆]

theorem shortCurve_b₈ : (shortCurve R a b).b₈ = -(a ^ 2) := by
  simp [shortCurve, WeierstrassCurve.b₈]

theorem shortCurve_c₄ : (shortCurve R a b).c₄ = -48 * a := by
  simp [shortCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem shortCurve_c₆ : (shortCurve R a b).c₆ = -864 * b := by
  simp [shortCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

theorem shortCurve_Δ : (shortCurve R a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Standard Weierstrass syzygy `c₄^3 - c₆^2 = 1728 * Δ` on short Weierstrass curves. -/
theorem shortCurve_c₄_cube_sub_c₆_sq :
    (shortCurve R a b).c₄ ^ 3 - (shortCurve R a b).c₆ ^ 2 = 1728 * (shortCurve R a b).Δ := by
  rw [shortCurve_c₄, shortCurve_c₆, shortCurve_Δ]
  ring

end CommRingInvariants

section FieldJInvariant

variable {F : Type*} [Field F]

/-- From `IsElliptic (shortCurve F a b)` over a field `F`, both `-16 ≠ 0` and
`4 * a^3 + 27 * b^2 ≠ 0` follow automatically. -/
theorem shortCurve_discr_factors_ne_zero {a b : F} [(shortCurve F a b).IsElliptic] :
    (-16 : F) ≠ 0 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  rw [shortCurve_Δ] at hΔ
  exact ⟨left_ne_zero_of_mul hΔ, right_ne_zero_of_mul hΔ⟩

/-- Exact `j`-invariant formula for any short Weierstrass elliptic curve over a field `F`:
`(shortCurve F a b).j = 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)`. -/
theorem shortCurve_j (a b : F) [(shortCurve F a b).IsElliptic] :
    (shortCurve F a b).j = 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) := by
  obtain ⟨h16, hden⟩ := shortCurve_discr_factors_ne_zero (a := a) (b := b)
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  have hj : (shortCurve F a b).j = (shortCurve F a b).c₄ ^ 3 / (shortCurve F a b).Δ := by
    rw [WeierstrassCurve.j, div_eq_inv_mul]
    congr 1
    exact Units.val_inv_eq_inv_val (shortCurve F a b).Δ'
  rw [hj, shortCurve_c₄, shortCurve_Δ, div_eq_div_iff (mul_ne_zero h16 hden) hden]
  ring

/-- Specialization `j = 0` for `y^2 = x^3 + b` (`IsElliptic`, hence `b ≠ 0`). -/
theorem shortCurve_j_zero (b : F) [(shortCurve F 0 b).IsElliptic] :
    (shortCurve F 0 b).j = 0 := by
  rw [shortCurve_j]
  simp

/-- Specialization `j = 1728` for `y^2 = x^3 + a * x` (`IsElliptic`, hence `a ≠ 0`). -/
theorem shortCurve_j_1728 (a : F) [(shortCurve F a 0).IsElliptic] :
    (shortCurve F a 0).j = 1728 := by
  have hden : 4 * a ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 :=
    (shortCurve_discr_factors_ne_zero (a := a) (b := 0)).2
  have h4a3 : (4 * a ^ 3 : F) ≠ 0 := by simpa using hden
  rw [shortCurve_j]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact mul_div_cancel_right₀ 1728 h4a3

/-- Characterization `j = 0 ↔ a = 0` when `(2 : F) ≠ 0` and `(3 : F) ≠ 0`. -/
theorem shortCurve_j_eq_zero_iff (a b : F) [(shortCurve F a b).IsElliptic]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (shortCurve F a b).j = 0 ↔ a = 0 := by
  obtain ⟨_, hden⟩ := shortCurve_discr_factors_ne_zero (a := a) (b := b)
  rw [shortCurve_j, div_eq_zero_iff]
  have h6912 : (1728 * 4 : F) ≠ 0 := by
    have heq : (1728 * 4 : F) = (2 : F) ^ 8 * (3 : F) ^ 3 := by norm_num
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 3 h3)
  constructor
  · intro h
    rcases h with hnum | hden0
    · have hnum' : (1728 * 4 : F) * a ^ 3 = 0 := by linear_combination hnum
      have ha3 : a ^ 3 = 0 := (mul_eq_zero.mp hnum').resolve_left h6912
      exact eq_zero_of_pow_eq_zero ha3
    · exact absurd hden0 hden
  · intro ha
    left
    rw [ha]
    ring

/-- Characterization `j = 1728 ↔ b = 0` when `(2 : F) ≠ 0` and `(3 : F) ≠ 0`. -/
theorem shortCurve_j_eq_1728_iff (a b : F) [(shortCurve F a b).IsElliptic]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (shortCurve F a b).j = 1728 ↔ b = 0 := by
  obtain ⟨_, hden⟩ := shortCurve_discr_factors_ne_zero (a := a) (b := b)
  rw [shortCurve_j, div_eq_iff hden]
  have hcoeff : (1728 * 27 : F) ≠ 0 := by
    have heq : (1728 * 27 : F) = (2 : F) ^ 6 * (3 : F) ^ 6 := by norm_num
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 h3)
  constructor
  · intro h
    have hb2 : (1728 * 27 : F) * b ^ 2 = 0 := by linear_combination -h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hb2).resolve_left hcoeff)
  · intro hb
    rw [hb]
    ring

end FieldJInvariant

end ECDLP.ShortWeierstrassInvariants
