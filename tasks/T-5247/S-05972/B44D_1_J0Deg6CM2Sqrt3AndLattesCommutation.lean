import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B44D_1

def phiS3X {F : Type*} [Field F] (b x : F) : F := -(x ^ 3 + 4 * b) / (3 * x ^ 2)
def phiS3Y {F : Type*} [Field F] (b s x y : F) : F := s * y * (x ^ 3 - 8 * b) / (9 * x ^ 3)

def dblX {F : Type*} [Field F] (b x : F) : F := x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))
def dblY {F : Type*} [Field F] (b x y : F) : F :=
  y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * (x ^ 3 + b) ^ 2)

def L2 {F : Type*} [Field F] (b t : F) : F := t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)
def L3 {F : Type*} [Field F] (b t : F) : F := -(t + 4 * b) ^ 3 / (27 * t ^ 2)

/-- `j = 0` Exact Degree-6 CM Endomorphism Commutation `[2](φ_{√-3}(P)) = φ_{√-3}([2]P)` on
    `y^2 = x^3 + b` & Exact Degree-12 Lattès Commutation `L_2(L_{√-3}(t)) = L_{√-3}(L_2(t))`. -/
theorem j0_deg6_cm_2sqrt3_and_lattes_commutation {F : Type*} [Field F]
    (b s x y : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : x ≠ 0) (hy : x ^ 3 + b ≠ 0) (hx8 : x ^ 3 - 8 * b ≠ 0) :
    (dblX b (phiS3X b x) = phiS3X b (dblX b x)) ∧
    (dblY b (phiS3X b x) (phiS3Y b s x y) = phiS3Y b s (dblX b x) (dblY b x y)) ∧
    (L2 b (L3 b (x ^ 3)) = L3 b (L2 b (x ^ 3))) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
  have h1 : (phiS3X b x) ^ 3 + b = -(x ^ 3 - 8 * b) ^ 2 * (x ^ 3 + b) / (27 * x ^ 6) := by
    unfold phiS3X; field_simp [h3, h27, hx]; ring
  have hd_ne : (phiS3X b x) ^ 3 + b ≠ 0 := by
    rw [h1]
    apply div_ne_zero
    · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx8)) hy
    · exact mul_ne_zero h27 (pow_ne_zero 6 hx)
  have hdx_ne : dblX b x ≠ 0 := by
    unfold dblX
    exact div_ne_zero (mul_ne_zero hx hx8) (mul_ne_zero h4 hy)
  have hL3b : L3 b (x ^ 3) + b = -(x ^ 3 - 8 * b) ^ 2 * (x ^ 3 + b) / (27 * x ^ 6) := by
    unfold L3; field_simp [h3, h27, hx]; ring
  have hL3_ne : L3 b (x ^ 3) + b ≠ 0 := by
    rw [hL3b]
    apply div_ne_zero
    · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx8)) hy
    · exact mul_ne_zero h27 (pow_ne_zero 6 hx)
  have hL2_ne : L2 b (x ^ 3) ≠ 0 := by
    unfold L2
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 3 hx8)) (mul_ne_zero h64 (pow_ne_zero 3 hy))
  refine ⟨?_, ?_, ?_⟩
  · unfold dblX; rw [h1]; unfold phiS3X
    field_simp [h2, h3, h4, h8, h9, h27, hx, hy, hx8]; ring
  · unfold dblY; rw [h1]; unfold dblX phiS3X phiS3Y
    field_simp [h2, h3, h4, h8, h9, h27, hx, hy, hx8]; ring
  · unfold L2; rw [hL3b]; unfold L3
    field_simp [h2, h3, h4, h8, h9, h27, h64, hx, hy, hx8]; ring

end B44D_1
