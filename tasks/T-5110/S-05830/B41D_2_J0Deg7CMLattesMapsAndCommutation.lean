import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41D_2

def lattesSqrtNeg3 {F : Type*} [Field F] (b t : F) : F :=
  -(t + 4 * b) ^ 3 / (27 * t ^ 2)

def lattes2MinusW {F : Type*} [Field F] (b ω t : F) : F :=
  let t1 := 4 * (2 + 3 * ω) * b / 7
  let c1 := 4 * (11 + 12 * ω) * b
  let c0 := 16 * (1 + 3 * ω) * b ^ 2
  t * (t ^ 2 + c1 * t + c0) ^ 3 / ((2 - ω) ^ 6 * (t - t1) ^ 6)

/-- Degree-7 `j = 0` `G_6`-Quotient CM Lattès Map `L_{2-ω}(t)`: Scaling Equivariance,
    Curve-Lift Factorization & Exact Degree-21 Commutation `L_{√-3}(L_{2-ω}(t)) = L_{2-ω}(L_{√-3}(t))`. -/
theorem j0_deg7_cm_lattes_and_commutation {F : Type*} [Field F]
    (b ω : F) (h3 : (3 : F) ≠ 0) (h7 : (7 : F) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    let t1 := 4 * (2 + 3 * ω) * b / 7
    let c1 := 4 * (11 + 12 * ω) * b
    let c0 := 16 * (1 + 3 * ω) * b ^ 2
    (∀ s t : F, s ≠ 0 → t ≠ t1 →
      lattes2MinusW (s * b) ω (s * t) = s * lattes2MinusW b ω t) ∧
    (∀ t : F, t ≠ t1 →
      lattes2MinusW b ω t + b =
        (t + b) * (t ^ 3 - (2 * c1 + 7 * t1) * t ^ 2 - (5 * c0 + 4 * c1 * t1) * t - c0 * t1) ^ 2 /
          ((2 - ω) ^ 6 * (t - t1) ^ 6)) ∧
    (∀ t : F, (t + 4 * b) ^ 3 + 27 * t1 * t ^ 2 = (t ^ 2 + c1 * t + c0) * (t - t1)) ∧
    (∀ t : F, t ≠ 0 → t ≠ t1 → t ^ 2 + c1 * t + c0 ≠ 0 →
      lattesSqrtNeg3 b (lattes2MinusW b ω t) = lattes2MinusW b ω (lattesSqrtNeg3 b t)) := by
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
  have hα : 2 - ω ≠ 0 := by
    intro h0
    have hmul : (2 - ω) * (3 + ω) = 7 := by
      calc (2 - ω) * (3 + ω) = 7 - (ω ^ 2 + ω + 1) := by ring
        _ = 7 := by rw [hω]; ring
    rw [h0, zero_mul] at hmul
    exact h7 hmul.symm
  have hα2 : (2 - ω) ^ 2 = 3 - 5 * ω := by
    calc (2 - ω) ^ 2 = (ω ^ 2 + ω + 1) + (3 - 5 * ω) := by ring
      _ = 3 - 5 * ω := by rw [hω]; ring
  have hα3 : (2 - ω) ^ 3 = 1 - 18 * ω := by
    rw [show (2 - ω) ^ 3 = (2 - ω) ^ 2 * (2 - ω) by ring, hα2]
    ring_nf; simp only [hω2]; ring
  have hα6 : (2 - ω) ^ 6 = -323 - 360 * ω := by
    rw [show (2 - ω) ^ 6 = ((2 - ω) ^ 3) ^ 2 by ring, hα3]
    ring_nf; simp only [hω2]; ring
  have hdeg3 : ∀ t : F,
      (t + 4 * b) ^ 3 + 27 * (4 * (2 + 3 * ω) * b / 7) * t ^ 2 =
        (t ^ 2 + 4 * (11 + 12 * ω) * b * t + 16 * (1 + 3 * ω) * b ^ 2) *
          (t - 4 * (2 + 3 * ω) * b / 7) := by
    intro t; field_simp [h7]; ring_nf; simp only [hω2]; ring
  have hdeg7 : ∀ t : F,
      t * (t ^ 2 + 4 * (11 + 12 * ω) * b * t + 16 * (1 + 3 * ω) * b ^ 2) ^ 3 +
        4 * b * (2 - ω) ^ 6 * (t - 4 * (2 + 3 * ω) * b / 7) ^ 6 =
        (t + 4 * b) *
          ((t + 4 * b) ^ 6 - 27 * (4 * (11 + 12 * ω) * b) * t ^ 2 * (t + 4 * b) ^ 3 +
           729 * (16 * (1 + 3 * ω) * b ^ 2) * t ^ 4) := by
    intro t; rw [hα6]; field_simp [h7]; ring_nf
    simp only [hω2, hω3, hω4, hω5, hω6, hω7]; ring
  refine ⟨?_, ?_, hdeg3, ?_⟩
  · intro s t hs hden
    unfold lattes2MinusW; dsimp only
    have hD : t - 4 * (2 + 3 * ω) * b / 7 ≠ 0 := sub_ne_zero.mpr hden
    have hDl : s * t - 4 * (2 + 3 * ω) * (s * b) / 7 = s * (t - 4 * (2 + 3 * ω) * b / 7) := by ring
    rw [hDl]
    set D := t - 4 * (2 + 3 * ω) * b / 7
    set α := 2 - ω
    have hαne : α ≠ 0 := hα
    field_simp [hs, hD, hαne]
  · intro t hden
    unfold lattes2MinusW; dsimp only
    set D := t - 4 * (2 + 3 * ω) * b / 7
    set α := 2 - ω
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hαne : α ≠ 0 := hα
    field_simp [hαne, hD]
    have hα6' : α ^ 6 = -323 - 360 * ω := hα6
    rw [hα6']
    dsimp only [D]
    field_simp [h7]
    ring_nf; simp only [hω2, hω3, hω4, hω5, hω6, hω7]; ring
  · intro t ht hden hQ
    unfold lattesSqrtNeg3 lattes2MinusW; dsimp only
    set t1 := 4 * (2 + 3 * ω) * b / 7
    set c1 := 4 * (11 + 12 * ω) * b
    set c0 := 16 * (1 + 3 * ω) * b ^ 2
    set α := 2 - ω
    set D := t - t1
    set Q := t ^ 2 + c1 * t + c0
    set U := t + 4 * b
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hαne : α ≠ 0 := hα
    have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 27 ^ 2 by ring]; exact pow_ne_zero 2 h27
    have h1 : t * Q ^ 3 / (α ^ 6 * D ^ 6) + 4 * b =
        U * (U ^ 6 - 27 * c1 * t ^ 2 * U ^ 3 + 729 * c0 * t ^ 4) / (α ^ 6 * D ^ 6) := by
      rw [div_add' _ _ _ (mul_ne_zero (pow_ne_zero 6 hαne) (pow_ne_zero 6 hD))]
      congr 1; rw [← mul_assoc]; exact hdeg7 t
    have h2 : -U ^ 3 / (27 * t ^ 2) - t1 = -(Q * D) / (27 * t ^ 2) := by
      have h3t := hdeg3 t
      field_simp [h27, ht]
      calc -U ^ 3 - 27 * t ^ 2 * t1 = -(U ^ 3 + 27 * t1 * t ^ 2) := by ring
        _ = -(Q * D) := by rw [h3t]
    have h3q : (-U ^ 3 / (27 * t ^ 2)) ^ 2 + c1 * (-U ^ 3 / (27 * t ^ 2)) + c0 =
        (U ^ 6 - 27 * c1 * t ^ 2 * U ^ 3 + 729 * c0 * t ^ 4) / (729 * t ^ 4) := by
      field_simp [h3, h27, h729, ht]; ring
    rw [h1, h2, h3q]
    set W := U ^ 6 - 27 * c1 * t ^ 2 * U ^ 3 + 729 * c0 * t ^ 4
    field_simp [h3, h27, h729, ht, hD, hQ, hαne]
    ring

end B41D_2
