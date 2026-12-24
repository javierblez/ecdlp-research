import Mathlib

open WeierstrassCurve

/-!
# T-7688: Short Weierstrass Curve Scaling and Quadratic-Twist j-Invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of short Weierstrass curve invariants, admissible scaling `(a, b) ↦ (u^4 a, u^6 b)`,
and quadratic-twist parameterization `(a, b) ↦ (d^2 a, d^3 b)`:

1. Generic short Weierstrass curve `shortCurve R a b : y^2 = x^3 + a * x + b` over any `[CommRing R]`:
   - `shortCurve_b₂`, `shortCurve_b₄`, `shortCurve_b₆`, `shortCurve_b₈`
   - `shortCurve_c₄`, `shortCurve_c₆`, `shortCurve_Δ`
2. Scaling `(a, b) ↦ (u^4 * a, u^6 * b)`:
   - Over `[CommRing R]`: `shortCurve_scale_b₄`, `shortCurve_scale_b₆`, `shortCurve_scale_b₈`,
     `shortCurve_scale_c₄` (`u^4 * c₄`), `shortCurve_scale_c₆` (`u^6 * c₆`),
     `shortCurve_scale_Δ` (`u^12 * Δ`).
   - Over `[Field F]` with `u ≠ 0`: `shortCurve_scale_isElliptic` (`IsElliptic` preserved),
     `shortCurve_scale_isElliptic_iff`, and `shortCurve_scale_j` (`j` invariant).
3. Quadratic twist `(a, b) ↦ (d^2 * a, d^3 * b)`:
   - Over `[CommRing R]`: `shortCurve_twist_b₄`, `shortCurve_twist_b₆`, `shortCurve_twist_b₈`,
     `shortCurve_twist_c₄` (`d^2 * c₄`), `shortCurve_twist_c₆` (`d^3 * c₆`),
     `shortCurve_twist_Δ` (`d^6 * Δ`), and `shortCurve_scale_eq_twist_sq`.
   - Over `[Field F]` with `d ≠ 0`: `shortCurve_twist_isElliptic` (`IsElliptic` preserved),
     `shortCurve_twist_isElliptic_iff`, and `shortCurve_twist_j` (`j` invariant).

Scope: pure algebraic curve invariant formalization; no named curves and no security/attack claim.
-/

namespace ECDLP.ShortWeierstrassScalingTwist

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

/-! ### Scaling `(a, b) ↦ (u^4 * a, u^6 * b)` over any `CommRing` -/

theorem shortCurve_scale_b₄ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).b₄ = u ^ 4 * (shortCurve R a b).b₄ := by
  rw [shortCurve_b₄, shortCurve_b₄]
  ring

theorem shortCurve_scale_b₆ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).b₆ = u ^ 6 * (shortCurve R a b).b₆ := by
  rw [shortCurve_b₆, shortCurve_b₆]
  ring

theorem shortCurve_scale_b₈ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).b₈ = u ^ 8 * (shortCurve R a b).b₈ := by
  rw [shortCurve_b₈, shortCurve_b₈]
  ring

theorem shortCurve_scale_c₄ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).c₄ = u ^ 4 * (shortCurve R a b).c₄ := by
  rw [shortCurve_c₄, shortCurve_c₄]
  ring

theorem shortCurve_scale_c₆ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).c₆ = u ^ 6 * (shortCurve R a b).c₆ := by
  rw [shortCurve_c₆, shortCurve_c₆]
  ring

theorem shortCurve_scale_Δ (u : R) :
    (shortCurve R (u ^ 4 * a) (u ^ 6 * b)).Δ = u ^ 12 * (shortCurve R a b).Δ := by
  rw [shortCurve_Δ, shortCurve_Δ]
  ring

/-! ### Quadratic twist `(a, b) ↦ (d^2 * a, d^3 * b)` over any `CommRing` -/

theorem shortCurve_twist_b₄ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).b₄ = d ^ 2 * (shortCurve R a b).b₄ := by
  rw [shortCurve_b₄, shortCurve_b₄]
  ring

theorem shortCurve_twist_b₆ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).b₆ = d ^ 3 * (shortCurve R a b).b₆ := by
  rw [shortCurve_b₆, shortCurve_b₆]
  ring

theorem shortCurve_twist_b₈ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).b₈ = d ^ 4 * (shortCurve R a b).b₈ := by
  rw [shortCurve_b₈, shortCurve_b₈]
  ring

theorem shortCurve_twist_c₄ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).c₄ = d ^ 2 * (shortCurve R a b).c₄ := by
  rw [shortCurve_c₄, shortCurve_c₄]
  ring

theorem shortCurve_twist_c₆ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).c₆ = d ^ 3 * (shortCurve R a b).c₆ := by
  rw [shortCurve_c₆, shortCurve_c₆]
  ring

theorem shortCurve_twist_Δ (d : R) :
    (shortCurve R (d ^ 2 * a) (d ^ 3 * b)).Δ = d ^ 6 * (shortCurve R a b).Δ := by
  rw [shortCurve_Δ, shortCurve_Δ]
  ring

/-- Scaling by `u` coincides with quadratic twisting by `d = u^2`. -/
theorem shortCurve_scale_eq_twist_sq (u : R) :
    shortCurve R (u ^ 4 * a) (u ^ 6 * b) = shortCurve R ((u ^ 2) ^ 2 * a) ((u ^ 2) ^ 3 * b) := by
  congr 1 <;> ring

end CommRingInvariants

section FieldScalingAndTwist

variable {F : Type*} [Field F]

/-- Helper expressing Mathlib's `WeierstrassCurve.j` as `W.c₄ ^ 3 / W.Δ` over any field. -/
theorem j_eq_c₄_cube_div_Δ (W : WeierstrassCurve F) [W.IsElliptic] :
    W.j = W.c₄ ^ 3 / W.Δ := by
  rw [WeierstrassCurve.j, div_eq_inv_mul]
  congr 1
  exact Units.val_inv_eq_inv_val W.Δ'

/-- Exact short Weierstrass `j`-invariant over any field. -/
theorem shortCurve_j (a b : F) [(shortCurve F a b).IsElliptic] :
    (shortCurve F a b).j = 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2) := by
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  rw [shortCurve_Δ] at hΔ
  have h16 : (-16 : F) ≠ 0 := left_ne_zero_of_mul hΔ
  have hden : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := right_ne_zero_of_mul hΔ
  rw [j_eq_c₄_cube_div_Δ, shortCurve_c₄, shortCurve_Δ,
    div_eq_div_iff (mul_ne_zero h16 hden) hden]
  ring

/-! ### Part (1): Scaling `(a, b) ↦ (u^4 * a, u^6 * b)` preserves `IsElliptic` and `j` -/

theorem shortCurve_scale_isElliptic (a b u : F) [(shortCurve F a b).IsElliptic] (hu : u ≠ 0) :
    (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).IsElliptic := by
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  have hΔ' : (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).Δ ≠ 0 := by
    rw [shortCurve_scale_Δ]
    exact mul_ne_zero (pow_ne_zero 12 hu) hΔ
  exact ⟨isUnit_iff_ne_zero.mpr hΔ'⟩

theorem shortCurve_scale_isElliptic_iff (a b u : F) (hu : u ≠ 0) :
    (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).IsElliptic ↔ (shortCurve F a b).IsElliptic := by
  constructor
  · intro h
    have hΔ' : (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).Δ ≠ 0 :=
      (@WeierstrassCurve.isUnit_Δ _ _ (shortCurve F (u ^ 4 * a) (u ^ 6 * b)) h).ne_zero
    rw [shortCurve_scale_Δ] at hΔ'
    exact ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hΔ')⟩
  · intro h
    exact @shortCurve_scale_isElliptic F _ a b u h hu

theorem shortCurve_scale_j (a b u : F) [(shortCurve F a b).IsElliptic] (hu : u ≠ 0) :
    letI := shortCurve_scale_isElliptic a b u hu
    (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).j = (shortCurve F a b).j := by
  let _ := shortCurve_scale_isElliptic a b u hu
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  have hΔ' : (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).Δ ≠ 0 :=
    (shortCurve F (u ^ 4 * a) (u ^ 6 * b)).isUnit_Δ.ne_zero
  rw [j_eq_c₄_cube_div_Δ, j_eq_c₄_cube_div_Δ, div_eq_div_iff hΔ' hΔ,
    shortCurve_scale_c₄, shortCurve_scale_Δ]
  ring

/-! ### Part (2): Quadratic twist `(a, b) ↦ (d^2 * a, d^3 * b)` preserves `IsElliptic` and `j` -/

theorem shortCurve_twist_isElliptic (a b d : F) [(shortCurve F a b).IsElliptic] (hd : d ≠ 0) :
    (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).IsElliptic := by
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  have hΔ' : (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).Δ ≠ 0 := by
    rw [shortCurve_twist_Δ]
    exact mul_ne_zero (pow_ne_zero 6 hd) hΔ
  exact ⟨isUnit_iff_ne_zero.mpr hΔ'⟩

theorem shortCurve_twist_isElliptic_iff (a b d : F) (hd : d ≠ 0) :
    (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).IsElliptic ↔ (shortCurve F a b).IsElliptic := by
  constructor
  · intro h
    have hΔ' : (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).Δ ≠ 0 :=
      (@WeierstrassCurve.isUnit_Δ _ _ (shortCurve F (d ^ 2 * a) (d ^ 3 * b)) h).ne_zero
    rw [shortCurve_twist_Δ] at hΔ'
    exact ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hΔ')⟩
  · intro h
    exact @shortCurve_twist_isElliptic F _ a b d h hd

theorem shortCurve_twist_j (a b d : F) [(shortCurve F a b).IsElliptic] (hd : d ≠ 0) :
    letI := shortCurve_twist_isElliptic a b d hd
    (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).j = (shortCurve F a b).j := by
  let _ := shortCurve_twist_isElliptic a b d hd
  have hΔ : (shortCurve F a b).Δ ≠ 0 := (shortCurve F a b).isUnit_Δ.ne_zero
  have hΔ' : (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).Δ ≠ 0 :=
    (shortCurve F (d ^ 2 * a) (d ^ 3 * b)).isUnit_Δ.ne_zero
  rw [j_eq_c₄_cube_div_Δ, j_eq_c₄_cube_div_Δ, div_eq_div_iff hΔ' hΔ,
    shortCurve_twist_c₄, shortCurve_twist_Δ]
  ring

end FieldScalingAndTwist

end ECDLP.ShortWeierstrassScalingTwist
