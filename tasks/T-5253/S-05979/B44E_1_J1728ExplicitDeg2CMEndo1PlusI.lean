import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B44E_1

def p1iX {F : Type*} [Field F] (a i x : F) : F := -i * (x ^ 2 + a) / (2 * x)
def p1iY {F : Type*} [Field F] (a i x y : F) : F := -(1 + i) * y * (x ^ 2 - a) / (4 * x ^ 2)

def m1iX {F : Type*} [Field F] (a i x : F) : F := i * (x ^ 2 + a) / (2 * x)
def m1iY {F : Type*} [Field F] (a i x y : F) : F := -(1 - i) * y * (x ^ 2 - a) / (4 * x ^ 2)

/-- `j = 1728` (`D = -4`, `y^2 = x^3 + a*x`) Explicit Degree-2 CM Endomorphisms `φ_{1+i}` &
    `φ_{1-i}`: Curve Preservation, Chord Identity, Exact `φ_{1-i} ∘ φ_{1+i} = [2]` & `φ_{1+i}^2 = φ_i ∘ [2]`. -/
theorem j1728_explicit_deg2_cm_1plusi {F : Type*} [Field F]
    (a i x y : F) (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (hon : y ^ 2 = x ^ 3 + a * x) (hx : x ≠ 0) (hy : y ≠ 0) (hxa : x ^ 2 + a ≠ 0) :
    let x1 := p1iX a i x
    let y1 := p1iY a i x y
    let sChord := (i * y - y) / (-x - x)
    let xChord := sChord ^ 2 - x - (-x)
    let yChord := sChord * (x - xChord) - y
    let sDbl := (3 * x ^ 2 + a) / (2 * y)
    let xDbl := sDbl ^ 2 - 2 * x
    let yDbl := sDbl * (x - xDbl) - y
    (y1 ^ 2 = x1 ^ 3 + a * x1) ∧
    (x1 = xChord ∧ y1 = yChord) ∧
    (m1iX a i x1 = xDbl ∧ m1iY a i x1 y1 = yDbl) ∧
    (p1iX a i x1 = -xDbl ∧ p1iY a i x1 y1 = i * yDbl) := by
  have hi_ne : i ≠ 0 := fun h0 => by rw [h0] at hi; norm_num at hi
  have hx1_ne : p1iX a i x ≠ 0 := by
    unfold p1iX
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hi_ne) hxa) (mul_ne_zero h2 hx)
  have hmx_ne : (-x - x) ≠ 0 := by
    have : -x - x = -(2 * x) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h2 hx)
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by ring]; exact pow_ne_zero 4 h2
  have h2m : (-1 - 1 : F) ≠ 0 := by rw [show (-1 - 1 : F) = -2 by ring]; exact neg_ne_zero.mpr h2
  have hi3 : i ^ 3 = -i := by calc i ^ 3 = i ^ 2 * i := by ring
    _ = -1 * i := by rw [hi]
    _ = -i := by ring
  have hi4 : i ^ 4 = 1 := by calc i ^ 4 = (i ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hi]
    _ = 1 := by ring
  have hi5 : i ^ 5 = i := by rw [show i ^ 5 = i ^ 4 * i by ring, hi4, one_mul]
  have hi6 : i ^ 6 = -1 := by rw [show i ^ 6 = i ^ 4 * i ^ 2 by ring, hi4, hi, one_mul]
  have hy4 : y ^ 4 = (x ^ 3 + a * x) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
  have hy3 : y ^ 3 = y * (x ^ 3 + a * x) := by rw [show y ^ 3 = y * y ^ 2 by ring, hon]
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold p1iX p1iY
    field_simp [h2, h4, h8, h16, hx]; ring_nf; simp only [hi, hi3, hi4, hon]; ring
  · unfold p1iX
    field_simp [h2, h4, h8, h2m, hx, hmx_ne]; ring_nf; simp only [hi, hon]; field_simp [h2, h4]; ring
  · unfold p1iY
    field_simp [h2, h4, h8, h2m, hx, hmx_ne]; ring_nf; simp only [hi, hi3, hon, hy3]; field_simp [h2, h4, h8]; ring
  · unfold m1iX p1iX
    field_simp [h2, h4, h8, hx, hy, hi_ne, hxa, hx1_ne]; ring_nf; simp only [hi, hi3, hon]; field_simp [h2, h4]; ring
  · unfold m1iY p1iX p1iY
    field_simp [h2, h4, h8, h16, hx, hy, hi_ne, hxa, hx1_ne]; ring_nf; simp only [hi, hi3, hi4, hi5, hi6, hon, hy3, hy4]; field_simp [h2, h4, h8, h16]; ring
  · unfold p1iX
    field_simp [h2, h4, h8, hx, hy, hi_ne, hxa, hx1_ne]; ring_nf; simp only [hi, hi3, hon]; field_simp [h2, h4]; ring
  · unfold p1iX p1iY
    field_simp [h2, h4, h8, h16, hx, hy, hi_ne, hxa, hx1_ne]; ring_nf; simp only [hi, hi3, hi4, hi5, hi6, hon, hy3, hy4]; field_simp [h2, h4, h8, h16]; ring

end B44E_1
