import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring

namespace ChordMatching

variable {K : Type*} [Field K]

theorem coefficient_criterion (h2 : (2 : K) ≠ 0) (a b u v w : K) :
    (∃ m c : K, m ^ 2 = u ∧ 2 * m * c = a - v ∧ c ^ 2 = b + w) ↔
      (u ≠ 0 ∧ IsSquare u ∧ (a - v) ^ 2 = 4 * u * (b + w)) ∨
        (u = 0 ∧ a = v ∧ IsSquare (b + w)) := by
  constructor
  · rintro ⟨m, c, hm, hmc, hc⟩
    by_cases hu : u = 0
    · have hm0 : m = 0 := by
        by_contra h
        exact (pow_ne_zero 2 h) (hm.trans hu)
      have hav : a = v := sub_eq_zero.mp (by simpa [hm0] using hmc.symm)
      exact Or.inr ⟨hu, hav, (isSquare_iff_exists_sq _).mpr ⟨c, hc.symm⟩⟩
    · refine Or.inl ⟨hu, (isSquare_iff_exists_sq _).mpr ⟨m, hm.symm⟩, ?_⟩
      calc
        (a - v) ^ 2 = (2 * m * c) ^ 2 := by rw [hmc]
        _ = 4 * m ^ 2 * c ^ 2 := by ring
        _ = 4 * u * (b + w) := by rw [hm, hc]
  · rintro (⟨hu, hsq, hrel⟩ | ⟨hu, hav, hsq⟩)
    · obtain ⟨m, hm⟩ := (isSquare_iff_exists_sq _).mp hsq
      have hm0 : m ≠ 0 := by
        intro h
        exact hu (by simpa [h] using hm)
      have hden : 2 * m ≠ 0 := mul_ne_zero h2 hm0
      let c : K := (a - v) / (2 * m)
      have hmc : 2 * m * c = a - v := mul_div_cancel₀ _ hden
      refine ⟨m, c, hm.symm, hmc, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hden)
      calc
        (2 * m) ^ 2 * c ^ 2 = (2 * m * c) ^ 2 := by ring
        _ = (a - v) ^ 2 := by rw [hmc]
        _ = 4 * u * (b + w) := hrel
        _ = (2 * m) ^ 2 * (b + w) := by rw [hm]; ring
    · obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp hsq
      exact ⟨0, c, by simpa using hu.symm, by simp [hav], hc.symm⟩

open Polynomial

private noncomputable def cubic (u v w : K) : Polynomial K :=
  monomial 3 1 - monomial 2 u + monomial 1 v - monomial 0 w

private theorem cubic_expression (u v w : K) :
    cubic u v w = X ^ 3 - C u * X ^ 2 + C v * X - C w := by
  simp only [cubic, monomial_one_right_eq_X_pow, C_mul_X_pow_eq_monomial,
    C_mul_X_eq_monomial, monomial_zero_left]

private theorem cubic_eq_iff {u v w u' v' w' : K} :
    cubic u v w = cubic u' v' w' ↔ u = u' ∧ v = v' ∧ w = w' := by
  constructor
  · intro h
    have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) h
    have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) h
    have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) h
    simp [cubic] at h₂ h₁ h₀
    exact ⟨h₂, h₁, h₀⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem match_coefficients (a b u v w m c : K) :
    (X ^ 3 + C a * X + C b) - (C m * X + C c) ^ 2 =
        X ^ 3 - C u * X ^ 2 + C v * X - C w ↔
      m ^ 2 = u ∧ 2 * m * c = a - v ∧ c ^ 2 = b + w := by
  have hexpand : (X ^ 3 + C a * X + C b) - (C m * X + C c) ^ 2 =
      cubic (m ^ 2) (a - 2 * m * c) (c ^ 2 - b) := by
    rw [cubic_expression]
    simp only [C_sub, C_mul, C_pow, C_ofNat]
    ring
  rw [hexpand, ← cubic_expression, cubic_eq_iff]
  constructor
  · rintro ⟨hm, hv, hw⟩
    exact ⟨hm, by rw [← hv]; ring, by rw [← hw]; ring⟩
  · rintro ⟨hm, hmc, hc⟩
    exact ⟨hm, by rw [hmc]; ring, by rw [hc]; ring⟩

theorem triple_criterion (h2 : (2 : K) ≠ 0) (a b x₁ x₂ x₃ : K) :
    let u := x₁ + x₂ + x₃
    let v := x₁ * x₂ + x₁ * x₃ + x₂ * x₃
    let w := x₁ * x₂ * x₃
    (∃ m c : K, (X ^ 3 + C a * X + C b) - (C m * X + C c) ^ 2 =
      (X - C x₁) * (X - C x₂) * (X - C x₃)) ↔
        (u ≠ 0 ∧ IsSquare u ∧ (a - v) ^ 2 = 4 * u * (b + w)) ∨
          (u = 0 ∧ a = v ∧ IsSquare (b + w)) := by
  dsimp only
  have hfactor : (X - C x₁) * (X - C x₂) * (X - C x₃) =
      X ^ 3 - C (x₁ + x₂ + x₃) * X ^ 2 + C (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * X -
        C (x₁ * x₂ * x₃) := by
    simp only [C_add, C_mul]
    ring
  simp_rw [hfactor, match_coefficients]
  exact coefficient_criterion h2 _ _ _ _ _

end ChordMatching

namespace ECDLP

/-- The field-valued abscissae `0, 1, 2` are distinct over `ZMod 5`. For the
curve with `a = 2` and `b = 0`, their symmetric values are `u = 3`, `v = 2`,
and `w = 0`. The eliminated equation holds, but `u` is not a square, so the
coefficient equations for a realizing line cannot hold. The abscissae are elements of the base field that specify the roots of the target cubic. -/
theorem chord_condition_without_rational_line :
    let a : ZMod 5 := 2
    let b : ZMod 5 := 0
    let x₁ : ZMod 5 := 0
    let x₂ : ZMod 5 := 1
    let x₃ : ZMod 5 := 2
    let u := x₁ + x₂ + x₃
    let v := x₁ * x₂ + x₁ * x₃ + x₂ * x₃
    let w := x₁ * x₂ * x₃
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      u = 3 ∧ v = 2 ∧ w = 0 ∧
      4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      (a - v) ^ 2 = 4 * u * (b + w) ∧
      (∀ m : ZMod 5, m ^ 2 ≠ u) ∧
      ¬ ∃ m c : ZMod 5, m ^ 2 = u ∧ 2 * m * c = a - v ∧ c ^ 2 = b + w := by
  have hnonsquare : ∀ m : ZMod 5, m ^ 2 ≠ 3 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, hnonsquare, ?_⟩
  rintro ⟨m, _, hm, _, _⟩
  exact hnonsquare m hm

end ECDLP
