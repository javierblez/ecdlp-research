import Mathlib.Tactic

/-!
# T-9461 (`ECDLP.R971J0.H2`): `φ`-Equivariance and `x^3 / b` Invariance of Sextic Scaling

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R971J0` (Wave R971 on `T-0104`):
1. Exact reduction contract `ECDLP.R971J0.H2` over any `[Field F]` (`b ≠ 0`, `u ≠ 0`):
   `u^2 * (ω * x) = ω * (u^2 * x)` and `(u^2 * x)^3 / (u^6 * b) = x^3 / b`.
2. Curve-invariant Weber coordinate `y^2 / b = x^3 / b + 1` and invariance under sextic scaling.
3. Full `G_6 = ⟨φ, [-1]⟩` orbit invariance of `x^3 / b` and faithful orbit separation
   `x1^3 / b = x2^3 / b ↔ x1 = x2 ∨ x1 = ω * x2 ∨ x1 = ω^2 * x2` from `ω^2 + ω + 1 = 0`.
4. Exact 1D Weber doubling descent `x2^3 / b = t * (t - 8)^3 / (64 * (t + 1)^3)` for `t = x^3 / b`.
-/

namespace ECDLP.R971J0

/-- Exact reduction contract `ECDLP.R971J0.H2`: over any `[Field F]` with `b ≠ 0` and
`u ≠ 0`, sextic scaling commutes with `x ↦ ω * x` and preserves `x^3 / b`. -/
theorem H2 {F : Type*} [Field F] (b u ω x : F)
    (hb : b ≠ 0) (hu : u ≠ 0) :
    u ^ 2 * (ω * x) = ω * (u ^ 2 * x) ∧
    (u ^ 2 * x) ^ 3 / (u ^ 6 * b) = x ^ 3 / b := by
  constructor
  · ring
  · field_simp [hb, hu]

/-- Invariance of `y^2 / b` under sextic scaling, and its curve identity `y^2 / b = x^3 / b + 1`. -/
theorem sextic_y2_over_b_inv {F : Type*} [Field F] (b u x y : F)
    (hb : b ≠ 0) (hu : u ≠ 0) (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 / (u ^ 6 * b) = y ^ 2 / b ∧
    y ^ 2 / b = x ^ 3 / b + 1 := by
  constructor
  · field_simp [hb, hu]
  · rw [h, add_div, div_self hb]

/-- From `ω^2 + ω + 1 = 0`, we have `ω^3 = 1` over any `[CommRing R]`. -/
theorem cube_of_prim_cube_root {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Full `G_6 = ⟨φ, [-1]⟩` orbit invariance of `x^3 / b` when `ω^2 + ω + 1 = 0`. -/
theorem weber_g6_orbit_invariant {F : Type*} [Field F] (b ω x : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (ω * x) ^ 3 / b = x ^ 3 / b ∧
    (ω ^ 2 * x) ^ 3 / b = x ^ 3 / b := by
  have hω3 : ω ^ 3 = 1 := cube_of_prim_cube_root hω
  constructor
  · rw [mul_pow, hω3, one_mul]
  · have hω6 : (ω ^ 2) ^ 3 = 1 := by
      calc
        (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hω3]
        _ = 1 := one_pow 2
    rw [mul_pow, hω6, one_mul]

/-- Exact polynomial factorization `x1^3 - x2^3 = (x1 - x2)*(x1 - ω*x2)*(x1 - ω^2*x2)`
whenever `ω^2 + ω + 1 = 0`. -/
theorem cube_diff_factorization {R : Type*} [CommRing R] (ω x1 x2 : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    x1 ^ 3 - x2 ^ 3 = (x1 - x2) * (x1 - ω * x2) * (x1 - ω ^ 2 * x2) := by
  linear_combination (x1 ^ 2 * x2 - x1 * x2 ^ 2 * ω + x2 ^ 3 * (ω - 1)) * hω

/-- Faithful `G_6`-orbit separation by the Weber invariant `x^3 / b`: for `b ≠ 0` and
`ω^2 + ω + 1 = 0`, two points share `x1^3 / b = x2^3 / b` iff `x1 ∈ {x2, ω*x2, ω^2*x2}`. -/
theorem weber_eq_iff_g6_x_orbit {F : Type*} [Field F] (b ω x1 x2 : F)
    (hb : b ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    x1 ^ 3 / b = x2 ^ 3 / b ↔
      x1 = x2 ∨ x1 = ω * x2 ∨ x1 = ω ^ 2 * x2 := by
  have hfac := cube_diff_factorization ω x1 x2 hω
  constructor
  · intro heq
    have hcube : x1 ^ 3 = x2 ^ 3 := by
      have hm := congrArg (fun t => t * b) heq
      rwa [div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb] at hm
    have hprod : (x1 - x2) * (x1 - ω * x2) * (x1 - ω ^ 2 * x2) = 0 := by
      rw [← hfac, sub_eq_zero]
      exact hcube
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact (weber_g6_orbit_invariant b ω x2 hω).1
    · exact (weber_g6_orbit_invariant b ω x2 hω).2

/-- Full `G_6`-equivariance of sextic scaling across all powers `ω^k` (`k = 0, 1, 2`) and negation. -/
theorem sextic_full_g6_equivariance {R : Type*} [CommRing R] (u ω x y : R) :
    u ^ 2 * (ω * x) = ω * (u ^ 2 * x) ∧
    u ^ 2 * (ω ^ 2 * x) = ω ^ 2 * (u ^ 2 * x) ∧
    u ^ 3 * (-y) = -(u ^ 3 * y) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Exact 1D Weber doubling descent on `E_b : y^2 = x^3 + b`: for `2 ≠ 0`, `b ≠ 0`, `y ≠ 0`,
letting `x2 = (3*x^2 / (2*y))^2 - 2*x` and `t = x^3 / b`, the doubled point's Weber
invariant depends purely on `t` via `x2^3 / b = t * (t - 8)^3 / (64 * (t + 1)^3)`. -/
theorem weber_dbl_descent {F : Type*} [Field F] (b x y : F)
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + b) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let t := x ^ 3 / b
    x2 ^ 3 / b = t * (t - 8) ^ 3 / (64 * (t + 1) ^ 3) := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hxb : x ^ 3 + b ≠ 0 := by rw [← hcurve]; exact hy2
  have ht1 : x ^ 3 / b + 1 ≠ 0 := by
    have : x ^ 3 / b + 1 = (x ^ 3 + b) / b := by field_simp [hb]
    rw [this]
    exact div_ne_zero hxb hb
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have h64 : (64 : F) ≠ 0 := by
    have h64eq : (64 : F) = 4 ^ 3 := by norm_num
    rw [h64eq]
    exact pow_ne_zero 3 h4
  have hx2_eq : ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by
    rw [← hcurve]
    field_simp [h2, h4, hy]
    rw [hcurve]
    ring
  dsimp only
  rw [hx2_eq]
  field_simp [h2, h4, h64, hb, hxb, ht1]
  ring

end ECDLP.R971J0
