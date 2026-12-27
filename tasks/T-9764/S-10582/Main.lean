import Mathlib

namespace ECDLP.R1084

/-- Legendre curve predicate: `y² = x(x - 1)(x - λ)` over a field `K`. -/
def OnLeg {K : Type*} [Field K] (lam x y : K) : Prop :=
  y ^ 2 = x * (x - 1) * (x - lam)

/-- Short Weierstrass coefficient `a = (-λ² + λ - 1) / 3`. -/
def legA {K : Type*} [Field K] (lam : K) : K :=
  (-lam ^ 2 + lam - 1) / 3

/-- Short Weierstrass coefficient `b = -((λ + 1)(2λ - 1)(λ - 2)) / 27`. -/
def legB {K : Type*} [Field K] (lam : K) : K :=
  -((lam + 1) * (2 * lam - 1) * (lam - 2)) / 27

/-- Shift from Legendre `x`-coordinate to short Weierstrass `u`-coordinate. -/
def legToSWX {K : Type*} [Field K] (lam x : K) : K :=
  x - (lam + 1) / 3

/-- Inverse shift from short Weierstrass `u`-coordinate to Legendre `x`-coordinate. -/
def swToLegX {K : Type*} [Field K] (lam u : K) : K :=
  u + (lam + 1) / 3

/-- Short Weierstrass curve predicate: `y² = x³ + a*x + b`. -/
def OnSW {K : Type*} [Field K] (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- The shift `legToSWX` is the left inverse of `swToLegX`. -/
theorem legToSWX_swToLegX {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (lam u : K) :
    legToSWX lam (swToLegX lam u) = u := by
  simp [legToSWX, swToLegX]
  <;> field_simp [h3]
  <;> ring_nf

/-- The shift `swToLegX` is the right inverse of `legToSWX`. -/
theorem swToLegX_legToSWX {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (lam x : K) :
    swToLegX lam (legToSWX lam x) = x := by
  simp [legToSWX, swToLegX]
  <;> field_simp [h3]
  <;> ring_nf

/-- Key ring identity: `x(x - 1)(x - λ) = u³ + legA(λ)·u + legB(λ)` where `u = x - (λ+1)/3`.
   Proved by clearing denominators (multiplying by 27, valid since `3 ≠ 0` in a field) and a
   pure ring calculation. -/
theorem leg_ring_identity {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {lam x : K} :
    x * (x - 1) * (x - lam) =
      (legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam := by
  have h₂₇ : (27 : K) ≠ 0 := by
    intro h
    apply h3
    have h₁ : (27 : K) = (3 : K) * (3 : K) * (3 : K) := by norm_num
    rw [h₁] at h
    have h₂ : (3 : K) * (3 : K) ≠ 0 := mul_ne_zero h3 h3
    have h₃ : (3 : K) * (3 : K) * (3 : K) ≠ 0 := mul_ne_zero h₂ h3
    exfalso
    apply h₃
    exact h

  have h₃ₗ : 3 * legToSWX lam x = 3 * x - (lam + 1) := by
    simp [legToSWX]
    <;> field_simp [h3]
    <;> ring_nf

  have h_u3 : 27 * (legToSWX lam x) ^ 3 = (3 * x - lam - 1) ^ 3 := by
    calc
      27 * (legToSWX lam x) ^ 3 = (3 * legToSWX lam x) ^ 3 := by ring_nf
      _ = (3 * x - (lam + 1)) ^ 3 := by rw [h₃ₗ]
      _ = (3 * x - lam - 1) ^ 3 := by ring_nf

  have h_legA_u : 27 * (legA lam * (legToSWX lam x)) =
      3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) := by
    calc
      27 * (legA lam * (legToSWX lam x)) = 9 * (-lam ^ 2 + lam - 1) * (legToSWX lam x) := by
        simp [legA]
        <;> field_simp [h3]
        <;> ring_nf
      _ = 3 * (-lam ^ 2 + lam - 1) * (3 * legToSWX lam x) := by ring_nf
      _ = 3 * (-lam ^ 2 + lam - 1) * (3 * x - (lam + 1)) := by rw [h₃ₗ]
      _ = 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) := by ring_nf

  have h_legB : 27 * legB lam = -((lam + 1) * (2 * lam - 1) * (lam - 2)) := by
    simp [legB]
    <;> field_simp [h₂₇]
    <;> ring_nf

  have h_cleared_RHS : 27 * ((legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam) =
      (3 * x - lam - 1) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) -
      (lam + 1) * (2 * lam - 1) * (lam - 2) := by
    calc
      27 * ((legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam)
        = 27 * (legToSWX lam x) ^ 3 + 27 * (legA lam * (legToSWX lam x)) + 27 * legB lam := by
          ring_nf
      _ = (3 * x - lam - 1) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) +
          -((lam + 1) * (2 * lam - 1) * (lam - 2)) := by
        rw [h_u3, h_legA_u, h_legB]
        <;> ring_nf
      _ = (3 * x - lam - 1) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) -
          (lam + 1) * (2 * lam - 1) * (lam - 2) := by ring_nf

  have h_cleared_LHS : 27 * (x * (x - 1) * (x - lam)) =
      (3 * x - lam - 1) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) -
      (lam + 1) * (2 * lam - 1) * (lam - 2) := by
    ring_nf

  have h₂₇_eq : 27 * (x * (x - 1) * (x - lam)) =
      27 * ((legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam) := by
    calc
      27 * (x * (x - 1) * (x - lam)) =
          (3 * x - lam - 1) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - lam - 1) -
          (lam + 1) * (2 * lam - 1) * (lam - 2) := h_cleared_LHS
      _ = 27 * ((legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam) := by
        rw [← h_cleared_RHS]

  apply mul_left_cancel₀ h₂₇
  exact h₂₇_eq

/-- H1: exact two-sided birational equivalence between the Legendre form and the short
   Weierstrass form, over any field `K` with `3 ≠ 0`, together with both inverse shift
   identities. -/
theorem H1 {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    ∀ (lam x y u : K),
      (OnLeg lam x y ↔ OnSW (legA lam) (legB lam) (legToSWX lam x) y) ∧
      legToSWX lam (swToLegX lam u) = u ∧
      swToLegX lam (legToSWX lam x) = x := by
  intro lam x y u
  have h₁ : OnLeg lam x y ↔ OnSW (legA lam) (legB lam) (legToSWX lam x) y := by
    constructor
    · -- (⇒) Legendre implies short Weierstrass
      intro h
      have h₂ : x * (x - 1) * (x - lam) =
          (legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam := leg_ring_identity h3
      calc
        y ^ 2 = x * (x - 1) * (x - lam) := h
        _ = (legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam := by exact h₂
    · -- (⇐) short Weierstrass implies Legendre
      intro h
      have h₂ : x * (x - 1) * (x - lam) =
          (legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam := leg_ring_identity h3
      calc
        y ^ 2 = (legToSWX lam x) ^ 3 + legA lam * (legToSWX lam x) + legB lam := h
        _ = x * (x - 1) * (x - lam) := by exact Eq.symm h₂
  have h₂ : legToSWX lam (swToLegX lam u) = u := legToSWX_swToLegX h3 lam u
  have h₃ : swToLegX lam (legToSWX lam x) = x := swToLegX_legToSWX h3 lam x
  exact ⟨h₁, h₂, h₃⟩

end ECDLP.R1084
