import Mathlib

/-!
# Quadratic-twist hom independence over prime fields

This file formalizes the elliptic-curve reduction for the quadratic-twist
discrete-log independence problem over a prime field `F_p = ZMod p` (`p > 3`).

Main results:

* `card_point_eq` and `card_twist_eq`: the point count of the short
  Weierstrass curve `y^2 = x^3 + a x + b` and of its quadratic twist
  `Y^2 = X^3 + a d^2 X + b d^3` satisfy `#E' = 2(p+1) - #E`.
* `card_taskForm_eq`: the task's twist model `d y^2 = x^3 + a x + b`
  is in explicit coordinate bijection with the Weierstrass twist model,
  so its point count also equals `2(p+1) - #E`.
* `hasse_boundary_classification`: under the squared Hasse feasibility
  condition `(p+1-r)^2 <= 4p`, if `r` is an odd prime dividing `p+1`, then
  `(p,r)` is one of the two boundary pairs `(5,3)` and `(13,7)`.
* `addMonoidHom_eq_zero_of_not_dvd_card`: a homomorphism from a group of
  prime order `r` to a group whose order is not divisible by `r` is zero.
* `twist_hom_eq_zero_outside_boundary`: consequently, outside the boundary
  pairs every additive homomorphism `E(F_p) -> E'(F_p)` is zero.
* `boundary_twist_card_eq_three_mul`: on the boundary pairs `#E' = 3 r`.
* `boundary_hom_exists`: if `r | #E'` and `r` is prime, there exists an
  explicit nonzero additive homomorphism `E(F_p) -> E'(F_p)` (obtained from
  a Cauchy element of order `r` in `E'(F_p)`).
-/

open WeierstrassCurve

namespace TwistIndependence

def HasseFeasible (p r : ℕ) : Prop :=
  (((p : ℤ) + 1 - (r : ℤ)) ^ 2 ≤ 4 * (p : ℤ))

private lemma hasse_boundary_classification {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hrodd : Odd r) (hdvd : r ∣ p + 1) (hH : HasseFeasible p r) :
    (p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7) := by
  obtain ⟨k, hk⟩ := hdvd
  have hpodd : Odd p := hp.odd_iff.mpr (by omega)
  have hp1even : Even (p + 1) := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp hpodd
    omega
  have hrk_even : Even (r * k) := by
    rw [← hk]
    exact hp1even
  have hk_not_odd : ¬ Odd k := by
    intro hkodd
    have hrk_odd : Odd (r * k) := (Nat.odd_mul.mpr ⟨hrodd, hkodd⟩)
    exact (Nat.not_even_iff_odd.mpr hrk_odd) hrk_even
  have hkeven : Even k := Nat.not_odd_iff_even.mp hk_not_odd
  have hkpos : 0 < k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have hk_ne_one : k ≠ 1 := by
    intro h1
    rw [h1] at hkeven
    norm_num at hkeven
  have hk_cases : k = 2 ∨ 4 ≤ k := by
    rcases hkeven with ⟨m, rfl⟩
    omega
  rcases hk_cases with hk2 | hk4
  · subst hk2
    have hp_eq : p = 2 * r - 1 := by omega
    have hpz : (p : ℤ) = 2 * (r : ℤ) - 1 := by omega
    have hH' : (r : ℤ) ^ 2 ≤ 4 * ((2 * (r : ℤ)) - 1) := by
      have h := hH
      unfold HasseFeasible at h
      rw [hpz] at h
      ring_nf at h ⊢
      exact h
    have hrle : r ≤ 7 := by
      have : (r : ℤ) ≤ 7 := by nlinarith [sq_nonneg ((r : ℤ) - 4)]
      omega
    have hrge : 3 ≤ r := by
      have := hr.two_le
      have hne2 : r ≠ 2 := by
        intro h2
        rw [h2] at hrodd
        norm_num at hrodd
      omega
    interval_cases r
    · left; omega
    · norm_num at hr
    · exfalso
      have hp9 : p = 9 := by omega
      norm_num [hp9] at hp
    · norm_num at hr
    · right; omega
  · have hkge : 4 ≤ k := hk4
    have hrge3 : 3 ≤ r := by
      have := hr.two_le
      have hne2 : r ≠ 2 := by
        intro h2
        rw [h2] at hrodd
        norm_num at hrodd
      omega
    have hH_int : ((r : ℤ) * ((k : ℤ) - 1)) ^ 2 ≤ 4 * ((r : ℤ) * (k : ℤ) - 1) := by
      have h := hH
      unfold HasseFeasible at h
      have hpz : (p : ℤ) = (r : ℤ) * (k : ℤ) - 1 := by
        have hcast : (p : ℤ) + 1 = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
        omega
      rw [hpz] at h
      have hleft : (r : ℤ) * (k : ℤ) - 1 + 1 - (r : ℤ) = (r : ℤ) * ((k : ℤ) - 1) := by ring
      rwa [hleft] at h
    have hkz : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkge
    have hrz : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrge3
    set A : ℤ := (r : ℤ) * ((k : ℤ) - 1) with hAdef
    have hB : (r : ℤ) * (k : ℤ) - 1 = A + (r : ℤ) - 1 := by
      rw [hAdef]; ring
    have hH2 : A ^ 2 ≤ 4 * (A + (r : ℤ) - 1) := by
      rw [hB] at hH_int
      exact hH_int
    have hA_ge : 3 * (r : ℤ) ≤ A := by
      rw [hAdef]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) by omega)
        (show (0 : ℤ) ≤ (k : ℤ) - 3 by omega)]
    have hA4_ge : 3 * (r : ℤ) - 4 ≤ A - 4 := by linarith
    have hpos1 : (0 : ℤ) ≤ 3 * (r : ℤ) := by omega
    have hpos2 : (0 : ℤ) ≤ 3 * (r : ℤ) - 4 := by omega
    have hlower : A * (A - 4) ≥ (3 * (r : ℤ)) * (3 * (r : ℤ) - 4) :=
      mul_le_mul hA_ge hA4_ge hpos2 (by omega)
    have hstep : A * (A - 4) ≤ 4 * (r : ℤ) - 4 := by nlinarith
    have hstrict : (3 * (r : ℤ)) * (3 * (r : ℤ) - 4) > 4 * (r : ℤ) - 4 := by
      nlinarith [sq_nonneg ((r : ℤ) - 2)]
    linarith

variable {p : ℕ} [Fact p.Prime]

/-- The short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortCurve (a b : ZMod p) : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

lemma shortCurve_equation_iff (a b : ZMod p) (x y : ZMod p) :
    WeierstrassCurve.Affine.Equation (shortCurve a b) x y ↔
      y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortCurve]

noncomputable def affineEquiv (a b : ZMod p) [(shortCurve a b).IsElliptic] :
    {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b} ≃
      {xy : ZMod p × ZMod p //
        WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2} where
  toFun := fun ⟨⟨x, y⟩, h⟩ =>
    ⟨(x, y), (WeierstrassCurve.Affine.equation_iff_nonsingular
      (W := shortCurve a b)).mp ((shortCurve_equation_iff a b x y).mpr h)⟩
  invFun := fun ⟨⟨x, y⟩, h⟩ =>
    ⟨(x, y), (shortCurve_equation_iff a b x y).mp
      ((WeierstrassCurve.Affine.equation_iff_nonsingular
        (W := shortCurve a b)).mpr h)⟩
  left_inv := by intro ⟨⟨x, y⟩, h⟩; rfl
  right_inv := by intro ⟨⟨x, y⟩, h⟩; rfl

lemma card_affine_solutions (a b : ZMod p) (hp2 : p ≠ 2) :
    (Fintype.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b} : ℤ)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) + 1) := by
  let e : {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b} ≃
      Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + a * x + b} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨(x, y), h⟩
      left_inv := by intro ⟨⟨x, y⟩, h⟩; rfl
      right_inv := by intro ⟨x, ⟨y, h⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  have h := quadraticChar_card_sqrts (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2) (x ^ 3 + a * x + b)
  have h' : (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 + a * x + b} : ℤ) =
      ({y : ZMod p | y ^ 2 = x ^ 3 + a * x + b}.toFinset.card : ℤ) := by
    rw [Set.toFinset_card]; rfl
  rw [h']; exact h

noncomputable instance (a b : ZMod p) :
    Fintype {xy : ZMod p × ZMod p //
      WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2} :=
  Fintype.ofFinite _

noncomputable instance (a b : ZMod p) :
    Fintype (WithZero {xy : ZMod p × ZMod p //
      WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2}) :=
  inferInstanceAs (Fintype (Option {xy : ZMod p × ZMod p //
    WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2}))

noncomputable instance (a b : ZMod p) : Fintype (Affine.Point (shortCurve a b)) :=
  Fintype.ofEquiv (WithZero {xy : ZMod p × ZMod p //
      WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2})
    (WeierstrassCurve.Affine.nonsingularPointEquiv (W' := shortCurve a b)).symm

lemma card_point_eq (a b : ZMod p) [(shortCurve a b).IsElliptic] (hp2 : p ≠ 2) :
    (Fintype.card (Affine.Point (shortCurve a b)) : ℤ)
      = 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) + 1) := by
  rw [Fintype.card_congr
    (WeierstrassCurve.Affine.nonsingularPointEquiv (W' := shortCurve a b))]
  change (Fintype.card (Option {xy : ZMod p × ZMod p //
    WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2}) : ℤ) =
    1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) + 1)
  rw [Fintype.card_option]
  push_cast
  have hcard : Fintype.card {xy : ZMod p × ZMod p //
        WeierstrassCurve.Affine.Nonsingular (shortCurve a b) xy.1 xy.2}
      = Fintype.card {xy : ZMod p × ZMod p //
          xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b} :=
    Fintype.card_congr (affineEquiv a b).symm
  rw [hcard, card_affine_solutions a b hp2]
  ring

/-- The quadratic twist `Y^2 = X^3 + a d^2 X + b d^3` of `shortCurve a b`. -/
def twistCurve (a b d : ZMod p) : WeierstrassCurve (ZMod p) :=
  shortCurve (a * d ^ 2) (b * d ^ 3)

noncomputable instance (a b d : ZMod p) : Fintype (Affine.Point (twistCurve a b d)) :=
  inferInstanceAs (Fintype (Affine.Point (shortCurve (a * d ^ 2) (b * d ^ 3))))

lemma twistCurve_Δ (a b d : ZMod p) :
    (twistCurve a b d).Δ = d ^ 6 * (shortCurve a b).Δ := by
  simp [twistCurve, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twistCurve_isElliptic (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hd0 : d ≠ 0) : (twistCurve a b d).IsElliptic := by
  refine ⟨?isUnit⟩
  rw [isUnit_iff_ne_zero, twistCurve_Δ]
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd0
  have hΔ : (shortCurve a b).Δ ≠ 0 := by
    have hu := (shortCurve a b).isUnit_Δ
    rwa [isUnit_iff_ne_zero] at hu
  exact mul_ne_zero hd6 hΔ

lemma sum_twist (a b d : ZMod p) (hd0 : d ≠ 0)
    (hd : quadraticChar (ZMod p) d = -1) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (a * d ^ 2) * x + b * d ^ 3))
      = - ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
  have hpoly : ∀ u : ZMod p,
      (d * u) ^ 3 + (a * d ^ 2) * (d * u) + b * d ^ 3
        = d ^ 3 * (u ^ 3 + a * u + b) := by
    intro u; ring
  have hd3 : quadraticChar (ZMod p) (d ^ 3) = -1 := by
    rw [map_pow, hd]
    norm_num
  calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (a * d ^ 2) * x + b * d ^ 3)
      = ∑ u : ZMod p, quadraticChar (ZMod p)
          ((d * u) ^ 3 + (a * d ^ 2) * (d * u) + b * d ^ 3) := by
        rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)]
        simp [Equiv.mulLeft₀]
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (d ^ 3 * (u ^ 3 + a * u + b)) := by
        apply Finset.sum_congr rfl; intro u _; rw [hpoly]
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (d ^ 3) *
          quadraticChar (ZMod p) (u ^ 3 + a * u + b) := by
        apply Finset.sum_congr rfl; intro u _; rw [map_mul]
    _ = quadraticChar (ZMod p) (d ^ 3) *
          ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u + b) := by
        rw [Finset.mul_sum]
    _ = - ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u + b) := by
        rw [hd3]; ring

lemma card_twist_eq (a b d : ZMod p)
    [(shortCurve a b).IsElliptic] [(twistCurve a b d).IsElliptic]
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1) :
    (Fintype.card (Affine.Point (twistCurve a b d)) : ℤ)
      = 2 * (p : ℤ) + 2 - Fintype.card (Affine.Point (shortCurve a b)) := by
  change (Fintype.card (Affine.Point (shortCurve (a * d ^ 2) (b * d ^ 3))) : ℤ)
      = 2 * (p : ℤ) + 2 - Fintype.card (Affine.Point (shortCurve a b))
  have : (shortCurve (a * d ^ 2) (b * d ^ 3)).IsElliptic := ‹(twistCurve a b d).IsElliptic›
  rw [card_point_eq (a := a * d ^ 2) (b := b * d ^ 3) (hp2 := hp2)]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [sum_twist a b d hd0 hd]
  have hE := card_point_eq (a := a) (b := b) (hp2 := hp2)
  have hE' : (Fintype.card (Affine.Point (shortCurve a b)) : ℤ)
      = 1 + (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
    rw [hE, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    ring
  linarith

/-- Affine solutions of the task's twist equation `d y^2 = x^3 + a x + b`. -/
abbrev TaskTwistAffine (a b d : ZMod p) :=
  {xy : ZMod p × ZMod p // d * xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b}

lemma card_taskTwist_affine (a b d : ZMod p) (hp2 : p ≠ 2) (hd0 : d ≠ 0)
    (hd : quadraticChar (ZMod p) d = -1) :
    (Fintype.card (TaskTwistAffine a b d) : ℤ)
      = ∑ x : ZMod p, (1 - quadraticChar (ZMod p) (x ^ 3 + a * x + b)) := by
  let e : TaskTwistAffine a b d ≃
      Σ x : ZMod p, {y : ZMod p // d * y ^ 2 = x ^ 3 + a * x + b} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨(x, y), h⟩
      left_inv := by intro ⟨⟨x, y⟩, h⟩; rfl
      right_inv := by intro ⟨x, ⟨y, h⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  let V : ZMod p := x ^ 3 + a * x + b
  have hiff : ∀ y : ZMod p, d * y ^ 2 = V ↔ y ^ 2 = d⁻¹ * V := by
    intro y
    constructor
    · intro h
      calc y ^ 2 = 1 * y ^ 2 := by ring
        _ = (d⁻¹ * d) * y ^ 2 := by rw [inv_mul_cancel₀ hd0]
        _ = d⁻¹ * (d * y ^ 2) := by ring
        _ = d⁻¹ * V := by rw [h]
    · intro h
      calc d * y ^ 2 = d * (d⁻¹ * V) := by rw [h]
        _ = (d * d⁻¹) * V := by ring
        _ = V := by rw [mul_inv_cancel₀ hd0, one_mul]
  have hcard : Fintype.card {y : ZMod p // d * y ^ 2 = V}
      = Fintype.card {y : ZMod p // y ^ 2 = d⁻¹ * V} := by
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨y, hy⟩ => ⟨y, (hiff y).mp hy⟩
        invFun := fun ⟨y, hy⟩ => ⟨y, (hiff y).mpr hy⟩
        left_inv := by intro ⟨y, hy⟩; rfl
        right_inv := by intro ⟨y, hy⟩; rfl }
  have h := quadraticChar_card_sqrts (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2) (d⁻¹ * V)
  have h' : (Fintype.card {y : ZMod p // y ^ 2 = d⁻¹ * V} : ℤ) =
      ({y : ZMod p | y ^ 2 = d⁻¹ * V}.toFinset.card : ℤ) := by
    rw [Set.toFinset_card]; rfl
  have hχinv : quadraticChar (ZMod p) d⁻¹ = -1 := by
    have hm := map_mul (quadraticChar (ZMod p)) d d⁻¹
    rw [mul_inv_cancel₀ hd0, map_one, hd] at hm
    linarith
  have hχmul := map_mul (quadraticChar (ZMod p)) d⁻¹ V
  rw [hχinv] at hχmul
  rw [hcard, h', h]
  simp only [V] at hχmul
  change (quadraticChar (ZMod p) (d⁻¹ * V) + 1 : ℤ) =
    1 - quadraticChar (ZMod p) V
  linarith

lemma card_taskTwist_affine_eq (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1) :
    (Fintype.card (TaskTwistAffine a b d) : ℤ)
      = 2 * (p : ℤ) + 1 - Fintype.card (Affine.Point (shortCurve a b)) := by
  rw [card_taskTwist_affine a b d hp2 hd0 hd]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hE := card_point_eq (a := a) (b := b) (hp2 := hp2)
  have hE' : (Fintype.card (Affine.Point (shortCurve a b)) : ℤ)
      = 1 + (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
    rw [hE, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    ring
  linarith

/-- Total point count (affine plus point at infinity) of the task twist model
`d y^2 = x^3 + a x + b`. -/
lemma card_taskTwist_total_eq (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1) :
    (1 + Fintype.card (TaskTwistAffine a b d) : ℤ)
      = 2 * ((p : ℤ) + 1) - Fintype.card (Affine.Point (shortCurve a b)) := by
  have h := card_taskTwist_affine_eq a b d hp2 hd0 hd
  linarith

lemma twist_card_nat_eq (a b d : ZMod p)
    [(shortCurve a b).IsElliptic] [(twistCurve a b d).IsElliptic]
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1) :
    Fintype.card (Affine.Point (twistCurve a b d))
      = 2 * (p + 1) - Fintype.card (Affine.Point (shortCurve a b)) := by
  have h := card_twist_eq a b d hp2 hd0 hd
  have hnonneg : (0 : ℤ) ≤ Fintype.card (Affine.Point (twistCurve a b d)) := by
    exact_mod_cast Nat.zero_le _
  have hrle : Fintype.card (Affine.Point (shortCurve a b)) ≤ 2 * (p + 1) := by
    omega
  have hgoal : (Fintype.card (Affine.Point (twistCurve a b d)) : ℤ)
      = ((2 * (p + 1) - Fintype.card (Affine.Point (shortCurve a b)) : ℕ) : ℤ) := by
    rw [h]
    have hcast : ((2 * (p + 1) - Fintype.card (Affine.Point (shortCurve a b)) : ℕ) : ℤ)
        = 2 * ((p : ℤ) + 1) - (Fintype.card (Affine.Point (shortCurve a b)) : ℤ) := by
      rw [Nat.cast_sub hrle]
      push_cast
      ring
    rw [hcast]
    ring
  exact_mod_cast hgoal

lemma addMonoidHom_eq_zero_of_not_dvd_card
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    {r : ℕ} (hG : Fintype.card G = r) (hr : r.Prime)
    (hndvd : ¬ r ∣ Fintype.card H) (f : G →+ H) : f = 0 := by
  ext x
  simp only [AddMonoidHom.zero_apply]
  by_contra hfx
  have hx_ne : x ≠ 0 := by
    intro hx
    exact hfx (by rw [hx, map_zero])
  have hx_ord_dvd : addOrderOf x ∣ r := by
    rw [← hG]
    exact addOrderOf_dvd_card
  have hx_ord_ne1 : addOrderOf x ≠ 1 := by
    intro h1
    exact hx_ne (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hx_ord : addOrderOf x = r := by
    rcases (Nat.dvd_prime hr).mp hx_ord_dvd with h1 | h2
    · exact absurd h1 hx_ord_ne1
    · exact h2
  have hfx_dvd : addOrderOf (f x) ∣ r := by
    simpa [hx_ord] using addOrderOf_map_dvd f x
  have hfx_ne1 : addOrderOf (f x) ≠ 1 := by
    intro h1
    exact hfx (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hfx_ord : addOrderOf (f x) = r := by
    rcases (Nat.dvd_prime hr).mp hfx_dvd with h1 | h2
    · exact absurd h1 hfx_ne1
    · exact h2
  have hdvd : r ∣ Fintype.card H := by
    rw [← hfx_ord]
    exact addOrderOf_dvd_card
  exact hndvd hdvd

lemma exists_nonzero_addMonoidHom_of_dvd_card
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    {r : ℕ} (hG : Fintype.card G = r) (hr : r.Prime)
    (hdvd : r ∣ Fintype.card H) : ∃ f : G →+ H, f ≠ 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have hGnat : Nat.card G = r := by
    rw [Nat.card_eq_fintype_card, hG]
  have : IsAddCyclic G := isAddCyclic_of_prime_card hGnat
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card r hdvd
  let fZ : ℤ →+ H := zmultiplesHom H y
  have hfZ : fZ (Nat.card G : ℤ) = 0 := by
    change (Nat.card G : ℤ) • y = 0
    have hcardz : (Nat.card G : ℤ) = (r : ℤ) := by exact_mod_cast hGnat
    rw [hcardz]
    change (r : ℤ) • y = 0
    have hry : r • y = 0 := by
      rw [← hy]
      exact addOrderOf_nsmul_eq_zero y
    simpa using hry
  let φ : ZMod (Nat.card G) →+ H := ZMod.lift (Nat.card G) ⟨fZ, hfZ⟩
  have hφ1 : φ (1 : ZMod (Nat.card G)) = y := by
    have hco := ZMod.lift_coe (Nat.card G) ⟨fZ, hfZ⟩ (1 : ℤ)
    simpa [φ, fZ] using hco
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hy
    have h1 : (1 : ℕ) = r := by simpa using hy
    exact hr.ne_one h1.symm
  let e : ZMod (Nat.card G) ≃+ G :=
    zmodAddCyclicAddEquiv (G := G) inferInstance
  let f : G →+ H := φ.comp e.symm.toAddMonoidHom
  refine ⟨f, ?_⟩
  intro hf
  have hzero : f (e 1) = 0 := by rw [hf]; rfl
  have hval : f (e 1) = y := by
    change φ (e.symm (e 1)) = y
    rw [e.symm_apply_apply]
    exact hφ1
  rw [hval] at hzero
  exact hy_ne hzero

lemma boundary_twist_card_eq_three_mul {p r : ℕ} [Fact p.Prime]
    (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    [(twistCurve a b d).IsElliptic]
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hex : (p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) :
    Fintype.card (Affine.Point (twistCurve a b d)) = 3 * r := by
  have ht := twist_card_nat_eq a b d hp2 hd0 hd
  rw [hE] at ht
  rcases hex with ⟨hp, hr⟩ | ⟨hp, hr⟩
  · subst hp; subst hr
    norm_num at ht ⊢
    exact ht
  · subst hp; subst hr
    norm_num at ht ⊢
    exact ht

theorem twist_hom_eq_zero_outside_boundary {p r : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hr : r.Prime) (hrodd : Odd r)
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hH : HasseFeasible p r)
    (hnot : ¬ ((p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7))) :
    ∀ f : Affine.Point (shortCurve a b) →+ Affine.Point (twistCurve a b d), f = 0 := by
  have hp2 : p ≠ 2 := by omega
  have : (twistCurve a b d).IsElliptic := twistCurve_isElliptic a b d hd0
  have hcardt := twist_card_nat_eq a b d hp2 hd0 hd
  rw [hE] at hcardt
  have hnotdvd_p1 : ¬ r ∣ p + 1 := by
    intro hdiv
    exact hnot (hasse_boundary_classification (Fact.out : p.Prime) hp3 hr hrodd hdiv hH)
  have hnotdvd_twist : ¬ r ∣ Fintype.card (Affine.Point (twistCurve a b d)) := by
    intro hdiv
    rw [hcardt] at hdiv
    have hpos : 0 < Fintype.card (Affine.Point (twistCurve a b d)) :=
      Fintype.card_pos_iff.mpr ⟨0⟩
    have hrle : r ≤ 2 * (p + 1) := by omega
    have hsub : 2 * (p + 1) = (2 * (p + 1) - r) + r := by omega
    have hdiv2 : r ∣ 2 * (p + 1) := by
      rw [hsub]
      exact dvd_add hdiv (dvd_refl r)
    rcases hr.dvd_mul.mp hdiv2 with h2 | hp1
    · have hrle2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hrge2 : 2 ≤ r := hr.two_le
      have hr_eq2 : r = 2 := by omega
      have hodd2 : Odd 2 := by simpa [hr_eq2] using hrodd
      norm_num at hodd2
    · exact hnotdvd_p1 hp1
  intro f
  exact addMonoidHom_eq_zero_of_not_dvd_card hE hr hnotdvd_twist f

theorem boundary_hom_exists {p r : ℕ} [Fact p.Prime]
    (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    [(twistCurve a b d).IsElliptic]
    (hr : r.Prime)
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hex : (p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) :
    ∃ f : Affine.Point (shortCurve a b) →+ Affine.Point (twistCurve a b d), f ≠ 0 := by
  have hcard3 := boundary_twist_card_eq_three_mul a b d hE hp2 hd0 hd hex
  have hdvd : r ∣ Fintype.card (Affine.Point (twistCurve a b d)) := by
    rw [hcard3]
    exact dvd_mul_left r 3
  exact exists_nonzero_addMonoidHom_of_dvd_card hE hr hdvd

theorem twist_card_divisibility_iff_boundary {p r : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hr : r.Prime) (hrodd : Odd r)
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hH : HasseFeasible p r) :
    r ∣ Fintype.card (Affine.Point (twistCurve a b d))
      ↔ ((p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) := by
  have hp2 : p ≠ 2 := by omega
  have : (twistCurve a b d).IsElliptic := twistCurve_isElliptic a b d hd0
  have hcardt := twist_card_nat_eq a b d hp2 hd0 hd
  rw [hE] at hcardt
  constructor
  · intro hdiv
    rw [hcardt] at hdiv
    have hpos : 0 < Fintype.card (Affine.Point (twistCurve a b d)) :=
      Fintype.card_pos_iff.mpr ⟨0⟩
    have hrle : r ≤ 2 * (p + 1) := by omega
    have hsub : 2 * (p + 1) = (2 * (p + 1) - r) + r := by omega
    have hdiv2 : r ∣ 2 * (p + 1) := by
      rw [hsub]
      exact dvd_add hdiv (dvd_refl r)
    rcases hr.dvd_mul.mp hdiv2 with h2 | hp1
    · have hrle2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hrge2 : 2 ≤ r := hr.two_le
      have hr_eq2 : r = 2 := by omega
      have hodd2 : Odd 2 := by simpa [hr_eq2] using hrodd
      norm_num at hodd2
    · exact hasse_boundary_classification (Fact.out : p.Prime) hp3 hr hrodd hp1 hH
  · intro hex
    have hcard3 := boundary_twist_card_eq_three_mul a b d hE hp2 hd0 hd hex
    rw [hcard3]
    exact dvd_mul_left r 3

lemma addOrderOf_eq_prime_of_nonzero_hom
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    {r : ℕ} (hG : Fintype.card G = r) (hr : r.Prime)
    {f : G →+ H} (hf : f ≠ 0) :
    addOrderOf f = r := by
  have hf_dvd : addOrderOf f ∣ r := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    ext x
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply]
    rw [← map_nsmul]
    have hx : r • x = 0 := by
      rw [← hG]
      exact card_nsmul_eq_zero (G := G) (x := x)
    rw [hx, map_zero]
  have hne1 : addOrderOf f ≠ 1 := by
    intro h1
    exact hf (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  rcases (Nat.dvd_prime hr).mp hf_dvd with h1 | h2
  · exact absurd h1 hne1
  · exact h2

theorem boundary_hom_order_eq_exists {p r : ℕ} [Fact p.Prime]
    (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    [(twistCurve a b d).IsElliptic]
    (hr : r.Prime)
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hp2 : p ≠ 2) (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hex : (p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) :
    ∃ f : Affine.Point (shortCurve a b) →+ Affine.Point (twistCurve a b d),
      f ≠ 0 ∧ addOrderOf f = r := by
  obtain ⟨f, hf⟩ := boundary_hom_exists a b d hr hE hp2 hd0 hd hex
  exact ⟨f, hf, addOrderOf_eq_prime_of_nonzero_hom hE hr hf⟩

/-- Full quadratic-twist hom-independence classification.

Outside the two boundary pairs `(5,3)` and `(13,7)`, every additive
homomorphism `E(F_p) -> E'(F_p)` is zero.  On the boundary pairs the twist
has `3r` points and there exists a nonzero homomorphism of additive order
`r`. -/
theorem twist_hom_classification {p r : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (a b d : ZMod p) [(shortCurve a b).IsElliptic]
    (hr : r.Prime) (hrodd : Odd r)
    (hE : Fintype.card (Affine.Point (shortCurve a b)) = r)
    (hd0 : d ≠ 0) (hd : quadraticChar (ZMod p) d = -1)
    (hH : HasseFeasible p r) :
    (¬ ((p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) →
      ∀ f : Affine.Point (shortCurve a b) →+ Affine.Point (twistCurve a b d), f = 0) ∧
    (((p = 5 ∧ r = 3) ∨ (p = 13 ∧ r = 7)) →
      Fintype.card (Affine.Point (twistCurve a b d)) = 3 * r ∧
      ∃ f : Affine.Point (shortCurve a b) →+ Affine.Point (twistCurve a b d),
        f ≠ 0 ∧ addOrderOf f = r) := by
  have hp2 : p ≠ 2 := by omega
  have : (twistCurve a b d).IsElliptic := twistCurve_isElliptic a b d hd0
  constructor
  · intro hnot
    exact twist_hom_eq_zero_outside_boundary hp3 a b d hr hrodd hE hd0 hd hH hnot
  · intro hex
    exact ⟨boundary_twist_card_eq_three_mul a b d hE hp2 hd0 hd hex,
      boundary_hom_order_eq_exists a b d hr hE hp2 hd0 hd hex⟩

end TwistIndependence
