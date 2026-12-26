import Mathlib

namespace ECDLP.R1077

/-- Affine predicate on the short-Weierstrass curve `y² = x³ + a*x + b` over a field `K`. -/
def OnAff {K : Type*} [Field K] (a b X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 + a * X + b

/-- Projective predicate on the short-Weierstrass curve `Y²*Z = X³ + a*X*Z² + b*Z³` over a field `K`. -/
def OnProj {K : Type*} [Field K] (a b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- H3.1: Setting `Z = 1` in the projective equation recovers the affine equation exactly. -/
theorem H3_1 {K : Type*} [Field K] {a b X Y : K} :
    OnProj a b X Y 1 ↔ OnAff a b X Y := by
  constructor
  · -- (⇒) dehomogenize at Z = 1
    intro h
    dsimp [OnProj] at h
    norm_num [one_pow] at h
    -- h : Y ^ 2 = X ^ 3 + a * X + b  (goal is definitionally OnAff)
    assumption
  · -- (⇐) embed the affine equation at Z = 1
    intro h
    dsimp [OnAff] at h
    -- h : Y ^ 2 = X ^ 3 + a * X + b ; goal : OnProj a b X Y 1
    dsimp [OnProj] at ⊢
    norm_num [one_pow] at h ⊢
    assumption

/-- H3.2: Dehomogenizing a projective point with `Z ≠ 0` yields an affine point on the curve. -/
theorem H3_2 {K : Type*} [Field K] {a b X Y Z : K} (hZ : Z ≠ 0) (h : OnProj a b X Y Z) :
    OnAff a b (X / Z) (Y / Z) := by
  have h₁ : (Y / Z) ^ 2 = (X / Z) ^ 3 + a * (X / Z) + b := by
    calc
      (Y / Z) ^ 2 = Y ^ 2 / Z ^ 2 := by
        field_simp [hZ]
        <;> ring
      _ = (Y ^ 2 * Z) / Z ^ 3 := by
        field_simp [hZ, pow_three]
        <;> ring
      _ = (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) / Z ^ 3 := by rw [h]
      _ = (X / Z) ^ 3 + a * (X / Z) + b := by
        field_simp [hZ, pow_three]
        <;> ring
  dsimp [OnAff] at h₁ ⊢
  exact h₁

/-- H3: the exact affine-to-projective embedding and Z ≠ 0 dehomogenization correspondence. -/
theorem H3 {K : Type*} [Field K] (a b X Y Z : K) (hZ : Z ≠ 0) :
    (OnProj a b X Y 1 ↔ OnAff a b X Y) ∧ (OnProj a b X Y Z → OnAff a b (X / Z) (Y / Z)) := by
  refine' ⟨H3_1, _⟩
  intro h
  exact H3_2 hZ h

end ECDLP.R1077
