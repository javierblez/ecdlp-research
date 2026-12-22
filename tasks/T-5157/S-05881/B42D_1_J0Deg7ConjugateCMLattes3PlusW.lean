import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B42D_1

def lattesSqrtNeg3 {F : Type*} [Field F] (b t : F) : F :=
  -(t + 4 * b) ^ 3 / (27 * t ^ 2)

def lattes3PlusW {F : Type*} [Field F] (b ω t : F) : F :=
  let t2 := -4 * (1 + 3 * ω) * b / 7
  let d1 := -4 * (1 + 12 * ω) * b
  let d0 := -16 * (2 + 3 * ω) * b ^ 2
  t * (t ^ 2 + d1 * t + d0) ^ 3 / ((3 + ω) ^ 6 * (t - t2) ^ 6)

/-- Conjugate Degree-7 `j = 0` `G_6`-Quotient CM Lattès Map `L_{3+ω}(t)`: Scaling Equivariance,
    Curve-Lift Factorization & Exact Degree-21 Commutation `L_{√-3}(L_{3+ω}(t)) = L_{3+ω}(L_{√-3}(t))`. -/
theorem j0_deg7_conjugate_cm_lattes_3plusw {F : Type*} [Field F]
    (b ω : F) (h3 : (3 : F) ≠ 0) (h7 : (7 : F) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    let t2 := -4 * (1 + 3 * ω) * b / 7
    let d1 := -4 * (1 + 12 * ω) * b
    let d0 := -16 * (2 + 3 * ω) * b ^ 2
    (∀ s t : F, s ≠ 0 → t ≠ t2 →
      lattes3PlusW (s * b) ω (s * t) = s * lattes3PlusW b ω t) ∧
    (∀ t : F, t ≠ t2 →
      lattes3PlusW b ω t + b =
        (t + b) * (t ^ 3 - (2 * d1 + 7 * t2) * t ^ 2 - (5 * d0 + 4 * d1 * t2) * t - d0 * t2) ^ 2 /
          ((3 + ω) ^ 6 * (t - t2) ^ 6)) ∧
    (∀ t : F, (t + 4 * b) ^ 3 + 27 * t2 * t ^ 2 = (t ^ 2 + d1 * t + d0) * (t - t2)) ∧
    (∀ t : F, t ≠ 0 → t ≠ t2 → t ^ 2 + d1 * t + d0 ≠ 0 →
      lattesSqrtNeg3 b (lattes3PlusW b ω t) = lattes3PlusW b ω (lattesSqrtNeg3 b t)) := by
  dsimp only
  have hω2 : ω ^ 2 = -ω - 1 := by
    calc ω ^ 2 = (ω ^ 2 + ω + 1) - ω - 1 := by ring
      _ = 0 - ω - 1 := by rw [hω]
      _ = -ω - 1 := by ring
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hω4 : ω ^ 4 = ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, hω3, one_mul]
  have hω5 : ω ^ 5 = -ω - 1 := by rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 by ring, hω3, one_mul, hω2]
  have hω6 : ω ^ 6 = 1 := by rw [show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω3, one_pow]
  have hω7 : ω ^ 7 = ω := by rw [show ω ^ 7 = ω ^ 6 * ω by ring, hω6, one_mul]
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have hβ : 3 + ω ≠ 0 := by
    intro h0
    have hmul : (2 - ω) * (3 + ω) = 7 := by
      calc (2 - ω) * (3 + ω) = 7 - (ω ^ 2 + ω + 1) := by ring
        _ = 7 := by rw [hω]; ring
    rw [h0, mul_zero] at hmul
    exact h7 hmul.symm
  have hβ2 : (3 + ω) ^ 2 = 8 + 5 * ω := by
    calc (3 + ω) ^ 2 = (ω ^ 2 + ω + 1) + (8 + 5 * ω) := by ring
      _ = 8 + 5 * ω := by rw [hω]; ring
  have hβ3 : (3 + ω) ^ 3 = 19 + 18 * ω := by
    rw [show (3 + ω) ^ 3 = (3 + ω) ^ 2 * (3 + ω) by ring, hβ2]
    ring_nf; simp only [hω2]; ring
  have hβ6 : (3 + ω) ^ 6 = 37 + 360 * ω := by
    rw [show (3 + ω) ^ 6 = ((3 + ω) ^ 3) ^ 2 by ring, hβ3]
    ring_nf; simp only [hω2]; ring
  have hdeg3 : ∀ t : F,
      (t + 4 * b) ^ 3 + 27 * (-4 * (1 + 3 * ω) * b / 7) * t ^ 2 =
        (t ^ 2 + -4 * (1 + 12 * ω) * b * t + -16 * (2 + 3 * ω) * b ^ 2) *
          (t - -4 * (1 + 3 * ω) * b / 7) := by
    intro t; field_simp [h7]; ring_nf; simp only [hω2]; ring
  have hdeg7 : ∀ t : F,
      t * (t ^ 2 + -4 * (1 + 12 * ω) * b * t + -16 * (2 + 3 * ω) * b ^ 2) ^ 3 +
        4 * b * (3 + ω) ^ 6 * (t - -4 * (1 + 3 * ω) * b / 7) ^ 6 =
        (t + 4 * b) *
          ((t + 4 * b) ^ 6 - 27 * (-4 * (1 + 12 * ω) * b) * t ^ 2 * (t + 4 * b) ^ 3 +
           729 * (-16 * (2 + 3 * ω) * b ^ 2) * t ^ 4) := by
    intro t; rw [hβ6]; field_simp [h7]; ring_nf
    simp only [hω2, hω3, hω4, hω5, hω6, hω7]; ring
  refine ⟨?_, ?_, hdeg3, ?_⟩
  · intro s t hs hden
    unfold lattes3PlusW; dsimp only
    have hD : t - -4 * (1 + 3 * ω) * b / 7 ≠ 0 := sub_ne_zero.mpr hden
    have hDl : s * t - -4 * (1 + 3 * ω) * (s * b) / 7 = s * (t - -4 * (1 + 3 * ω) * b / 7) := by ring
    rw [hDl]
    set D := t - -4 * (1 + 3 * ω) * b / 7
    set β := 3 + ω
    have hβne : β ≠ 0 := hβ
    field_simp [hs, hD, hβne]
  · intro t hden
    unfold lattes3PlusW; dsimp only
    set D := t - -4 * (1 + 3 * ω) * b / 7
    set β := 3 + ω
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hβne : β ≠ 0 := hβ
    field_simp [hβne, hD]
    have hβ6' : β ^ 6 = 37 + 360 * ω := hβ6
    rw [hβ6']
    dsimp only [D]
    field_simp [h7]
    ring_nf; simp only [hω2, hω3, hω4, hω5, hω6, hω7]; ring
  · intro t ht hden hQ
    unfold lattesSqrtNeg3 lattes3PlusW; dsimp only
    set t2 := -4 * (1 + 3 * ω) * b / 7
    set d1 := -4 * (1 + 12 * ω) * b
    set d0 := -16 * (2 + 3 * ω) * b ^ 2
    set β := 3 + ω
    set D := t - t2
    set Q := t ^ 2 + d1 * t + d0
    set U := t + 4 * b
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hβne : β ≠ 0 := hβ
    have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 27 ^ 2 by ring]; exact pow_ne_zero 2 h27
    have h1 : t * Q ^ 3 / (β ^ 6 * D ^ 6) + 4 * b =
        U * (U ^ 6 - 27 * d1 * t ^ 2 * U ^ 3 + 729 * d0 * t ^ 4) / (β ^ 6 * D ^ 6) := by
      rw [div_add' _ _ _ (mul_ne_zero (pow_ne_zero 6 hβne) (pow_ne_zero 6 hD))]
      congr 1; rw [← mul_assoc]; exact hdeg7 t
    have h2 : -U ^ 3 / (27 * t ^ 2) - t2 = -(Q * D) / (27 * t ^ 2) := by
      have h3t := hdeg3 t
      field_simp [h27, ht]
      calc -U ^ 3 - 27 * t ^ 2 * t2 = -(U ^ 3 + 27 * t2 * t ^ 2) := by ring
        _ = -(Q * D) := by rw [h3t]
    have h3q : (-U ^ 3 / (27 * t ^ 2)) ^ 2 + d1 * (-U ^ 3 / (27 * t ^ 2)) + d0 =
        (U ^ 6 - 27 * d1 * t ^ 2 * U ^ 3 + 729 * d0 * t ^ 4) / (729 * t ^ 4) := by
      field_simp [h3, h27, h729, ht]; ring
    rw [h1, h2, h3q]
    set W := U ^ 6 - 27 * d1 * t ^ 2 * U ^ 3 + 729 * d0 * t ^ 4
    field_simp [h3, h27, h729, ht, hD, hQ, hβne]
    ring

end B42D_1
