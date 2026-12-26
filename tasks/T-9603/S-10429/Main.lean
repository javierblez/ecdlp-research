import Mathlib.Tactic
import Mathlib.Algebra.Field.Basic

-- R979.H2: CM φ-equivariance and negation-equivariance of the j = 0 Vélu 3-isogeny.
-- iso3X(b, x) := (x³ + 4b) / x² ;  iso3Y(b, x, y) := y · (x³ − 8b) / x³
-- β² + β + 1 = 0 → β³ = 1 (and β ≠ 0). Ring arithmetic + field division with
-- nonzero denominators only — no sorry, no custom axioms.

namespace R979

def iso3X {K : Type*} [Field K] (b x : K) : K :=
  (x ^ 3 + 4 * b) / x ^ 2

def iso3Y {K : Type*} [Field K] (b x y : K) : K :=
  y * (x ^ 3 - 8 * b) / x ^ 3

structure H2 (K : Type*) [Field K] where
  h_iso3X_beta : ∀ (β b x y : K), β ^ 2 + β + 1 = 0 → x ≠ 0 → iso3X b (β * x) = β * iso3X b x
  h_iso3Y_beta : ∀ (β b x y : K), β ^ 2 + β + 1 = 0 → x ≠ 0 → iso3Y b (β * x) y = iso3Y b x y
  h_iso3Y_neg  : ∀ (β b x y : K), β ^ 2 + β + 1 = 0 → x ≠ 0 → iso3Y b x (-y) = -iso3Y b x y

open H2

lemma beta_cube_eq_one {K : Type*} [Field K] {β : K} (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have h₂ : β ^ 3 - 1 = 0 := by
    calc
      β ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
      _ = (β - 1) * 0 := by rw [hβ]
      _ = 0 := by ring
  -- β³ − 1 = 0  implies  β³ = 1
  exact eq_of_sub_eq_zero h₂

lemma beta_ne_zero {K : Type*} [Field K] {β : K} (hβ : β ^ 2 + β + 1 = 0) : β ≠ 0 := by
  intro h
  rw [h] at hβ
  norm_num at hβ
  <;> simp_all [Field.ext_iff]

theorem h2_proof {K : Type*} [Field K] : R979.H2 K :=
  ⟨
    fun β b x y hβ hx =>
      have h₁ : β ^ 3 = 1 := beta_cube_eq_one hβ
      have h₂ : β ≠ 0 := beta_ne_zero hβ
      have h₃ : β * x ≠ 0 := mul_ne_zero h₂ hx
      have h₄ : β ^ 2 * x ^ 2 ≠ 0 := by
        apply mul_ne_zero
        · exact pow_ne_zero 2 h₂
        · exact pow_ne_zero 2 hx
      calc
        iso3X b (β * x) = ((β * x) ^ 3 + 4 * b) / (β * x) ^ 2 := rfl
        _ = (β ^ 3 * x ^ 3 + 4 * b) / (β ^ 2 * x ^ 2) := by ring_nf
        _ = (x ^ 3 + 4 * b) / (β ^ 2 * x ^ 2) := by
          have h₁' : β ^ 3 = 1 := h₁
          calc
            (β ^ 3 * x ^ 3 + 4 * b) / (β ^ 2 * x ^ 2) = (1 * x ^ 3 + 4 * b) / (β ^ 2 * x ^ 2) := by
              rw [h₁']
              <;> ring_nf
            _ = (x ^ 3 + 4 * b) / (β ^ 2 * x ^ 2) := by ring_nf
        _ = β * ((x ^ 3 + 4 * b) / x ^ 2) := by
          have h₅ : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
          field_simp [h₄, h₅]
          <;> ring_nf
          <;> rw [h₁]
          <;> ring_nf
        _ = β * iso3X b x := rfl
    ,
    fun β b x y hβ hx =>
      have h₁ : β ^ 3 = 1 := beta_cube_eq_one hβ
      have h₂ : β ≠ 0 := beta_ne_zero hβ
      have h₃ : β * x ≠ 0 := mul_ne_zero h₂ hx
      calc
        iso3Y b (β * x) y = y * ((β * x) ^ 3 - 8 * b) / (β * x) ^ 3 := rfl
        _ = y * (β ^ 3 * x ^ 3 - 8 * b) / (β ^ 3 * x ^ 3) := by ring_nf
        _ = y * (x ^ 3 - 8 * b) / x ^ 3 := by
          have h₁' : β ^ 3 = 1 := h₁
          rw [h₁']
          <;> ring_nf
        _ = iso3Y b x y := rfl
    ,
    fun β b x y hβ hx =>
      have h₁ : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      calc
        iso3Y b x (-y) = (-y) * (x ^ 3 - 8 * b) / x ^ 3 := rfl
        _ = - (y * (x ^ 3 - 8 * b) / x ^ 3) := by
          field_simp [h₁]
          <;> ring_nf
        _ = -iso3Y b x y := rfl
  ⟩
