import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31E_2

def phiSqrtNeg2 {F : Type*} [Field F] (c s : F) (P : F × F) : F × F :=
  let d := P.1 - 4 * c
  (-(P.1 + 18 * c ^ 2 / d) / 2, P.2 * (1 - 18 * c ^ 2 / d ^ 2) / (-2 * s))

def e8Dbl {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 - 30 * c ^ 2) / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

/-- Classical `D = -8` (`j = 8000 = 20^3`, Bandersnatch CM!) Explicit Degree-2 Endomorphism `[√(-2)]`
    & Characteristic Equation `φ(φ(P)) = [-2]P` Theorem over ANY `Field F` (`2 ≠ 0, s^2 = -2`). -/
theorem d8_sqrt_neg2_endomorphism_sq_eq_neg2 {F : Type*} [Field F] (c s x y : F)
    (h2 : (2 : F) ≠ 0) (hs : s ^ 2 = -2) (hy : y ≠ 0)
    (hon : y ^ 2 = x ^ 3 - 30 * c ^ 2 * x + 56 * c ^ 3)
    (hd1 : x - 4 * c ≠ 0)
    (hd2 : (phiSqrtNeg2 c s (x, y)).1 - 4 * c ≠ 0) :
    (1728 * 4 * (-30 * c ^ 2) ^ 3 = 8000 * (4 * (-30 * c ^ 2) ^ 3 + 27 * (56 * c ^ 3) ^ 2)) ∧
    ((4 * c) ^ 3 - 30 * c ^ 2 * (4 * c) + 56 * c ^ 3 = 0) ∧
    (let (x1, y1) := phiSqrtNeg2 c s (x, y)
     y1 ^ 2 = x1 ^ 3 - 30 * c ^ 2 * x1 + 56 * c ^ 3) ∧
    (phiSqrtNeg2 c s (x, -y) = ((phiSqrtNeg2 c s (x, y)).1, -(phiSqrtNeg2 c s (x, y)).2)) ∧
    (let (x2, y2) := phiSqrtNeg2 c s (phiSqrtNeg2 c s (x, y))
     let (xd, yd) := e8Dbl c (x, y)
     x2 = xd ∧ y2 = -yd) := by
  dsimp only
  have hsne : s ≠ 0 := by
    intro h0; rw [h0] at hs
    apply h2
    calc (2 : F) = -(-2) := by ring
      _ = -(0 ^ 2) := by rw [← hs]
      _ = 0 := by ring
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  have hsub : -(x + 18 * c ^ 2 / (x - 4 * c)) / 2 - 4 * c =
      -(x ^ 2 + 4 * c * x - 14 * c ^ 2) / (2 * (x - 4 * c)) := by
    set d1 := x - 4 * c
    have hd1' : d1 ≠ 0 := hd1
    field_simp [h2, hd1']; dsimp only [d1]; ring
  have hq : x ^ 2 + 4 * c * x - 14 * c ^ 2 ≠ 0 := by
    intro h0; apply hd2; unfold phiSqrtNeg2; dsimp only
    rw [hsub, h0]; simp
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩
  · unfold phiSqrtNeg2; dsimp only
    set d1 := x - 4 * c
    have hd1' : d1 ≠ 0 := hd1
    field_simp [h2, h4, h8, hsne, hd1']
    rw [hon, hs]; dsimp only [d1]; ring
  · unfold phiSqrtNeg2; dsimp only
    exact Prod.ext rfl (by ring)
  · unfold phiSqrtNeg2 e8Dbl; dsimp only
    rw [hsub]
    set d1 := x - 4 * c
    set q := x ^ 2 + 4 * c * x - 14 * c ^ 2
    have hd1' : d1 ≠ 0 := hd1
    have hq' : q ≠ 0 := hq
    field_simp [h2, h4, hy, hd1', hq']
    rw [hon]; dsimp only [d1, q]; ring
  · unfold phiSqrtNeg2 e8Dbl; dsimp only
    rw [hsub]
    set d1 := x - 4 * c
    set q := x ^ 2 + 4 * c * x - 14 * c ^ 2
    have hd1' : d1 ≠ 0 := hd1
    have hq' : q ≠ 0 := hq
    field_simp [h2, h4, h8, hsne, hy, hd1', hq']
    have hy4 : y ^ 4 = (x ^ 3 - 30 * c ^ 2 * x + 56 * c ^ 3) ^ 2 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = _ := by rw [hon]
    ring_nf; simp only [hs, hon, hy4]; dsimp only [d1, q]; ring

end B31E_2
