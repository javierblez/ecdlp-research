import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B47E_2

def p2iD {F : Type*} [Field F] (a i x : F) : F := (2 + i) * x ^ 2 + i * a
def p2iX {F : Type*} [Field F] (a i x : F) : F :=
  x * (x ^ 4 + (2 - 4 * i) * a * x ^ 2 - (3 + 4 * i) * a ^ 2) / (p2iD a i x) ^ 2
def p2iY {F : Type*} [Field F] (a i x y : F) : F :=
  y * (x ^ 6 + (-1 + 6 * i) * a * x ^ 4 + (15 + 12 * i) * a ^ 2 * x ^ 2 + (1 - 2 * i) * a ^ 3) / (p2iD a i x) ^ 3

/-- `j = 1728` (`D = -4`, `y^2 = x^3 + a*x`) Explicit Degree-5 CM Self-Endomorphism `φ_{2+i}(x, y)`:
    Exact Curve Preservation & Exact Affine Sum Identity `φ_{2+i}(P) = [2]P + φ_i(P)` over ANY `Field F`. -/
theorem j1728_explicit_deg5_cm_2plusi {F : Type*} [Field F]
    (a i x y : F) (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (hon : y ^ 2 = x ^ 3 + a * x) (hy : y ≠ 0)
    (hD : p2iD a i x ≠ 0) (hDc : (2 - i) * x ^ 2 - i * a ≠ 0) :
    let x1 := p2iX a i x
    let y1 := p2iY a i x y
    let s2 := (3 * x ^ 2 + a) / (2 * y)
    let x2 := s2 ^ 2 - 2 * x
    let y2 := s2 * (x - x2) - y
    let sc := (i * y - y2) / (-x - x2)
    let xc := sc ^ 2 - x2 - (-x)
    let yc := sc * (x2 - xc) - y2
    (y1 ^ 2 = x1 ^ 3 + a * x1) ∧ (x1 = xc ∧ y1 = yc) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have hi3 : i ^ 3 = -i := by rw [show i ^ 3 = i ^ 2 * i by ring, hi]; ring
  have hi4 : i ^ 4 = 1 := by rw [show i ^ 4 = (i ^ 2) ^ 2 by ring, hi]; ring
  have hi5 : i ^ 5 = i := by rw [show i ^ 5 = i ^ 4 * i by ring, hi4, one_mul]
  have hi6 : i ^ 6 = -1 := by rw [show i ^ 6 = i ^ 4 * i ^ 2 by ring, hi4, hi, one_mul]
  have hy4 : y ^ 4 = (x ^ 3 + a * x) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
  have hx2 : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 - a) ^ 2 / (4 * y ^ 2) := by
    field_simp [h2, h4, hy]; rw [hon]; ring
  have hy2 : (3 * x ^ 2 + a) / (2 * y) * (x - ((3 * x ^ 2 + a) / (2 * y)) ^ 2 + 2 * x) - y =
      (x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3) / (8 * y ^ 3) := by
    field_simp [h2, h4, h8, hy]; rw [hy4, hon]; ring
  have hy2' : (3 * x ^ 2 + a) / (2 * y) * (x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x)) - y =
      (x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3) / (8 * y ^ 3) := by
    rw [show x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) = x - ((3 * x ^ 2 + a) / (2 * y)) ^ 2 + 2 * x by ring]
    exact hy2
  have hfac5 : 5 * x ^ 4 + 2 * a * x ^ 2 + a ^ 2 = p2iD a i x * ((2 - i) * x ^ 2 - i * a) := by
    unfold p2iD
    calc 5 * x ^ 4 + 2 * a * x ^ 2 + a ^ 2
        = (4 - i ^ 2) * x ^ 4 + (-2 * i ^ 2) * a * x ^ 2 + (-i ^ 2) * a ^ 2 := by rw [hi]; ring
      _ = ((2 + i) * x ^ 2 + i * a) * ((2 - i) * x ^ 2 - i * a) := by ring
  have hdx : -x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) =
      -(p2iD a i x * ((2 - i) * x ^ 2 - i * a)) / (4 * y ^ 2) := by
    rw [hx2, ← hfac5]; field_simp [h4, hy]; rw [hon]; ring
  have hsc_num : i * y - ((x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3) / (8 * y ^ 3)) =
      -((2 - i) * x ^ 2 - i * a) * ((2 - 3 * i) * x ^ 4 + (6 - 4 * i) * a * x ^ 2 - i * a ^ 2) /
      (8 * y ^ 3) := by
    have hden : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy)
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    calc i * y * (8 * y ^ 3) - (x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3)
        = 8 * i * y ^ 4 - (x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3) := by ring
      _ = 8 * i * (x ^ 3 + a * x) ^ 2 - (x ^ 6 + 5 * a * x ^ 4 - 5 * a ^ 2 * x ^ 2 - a ^ 3) := by rw [hy4]
      _ = -((2 - i) * x ^ 2 - i * a) * ((2 - 3 * i) * x ^ 4 + (6 - 4 * i) * a * x ^ 2 - i * a ^ 2) := by
            ring_nf; simp only [hi]; ring
  have hsc : (i * y - ((3 * x ^ 2 + a) / (2 * y) * (x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x)) - y)) /
      (-x - (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x)) =
      ((2 - 3 * i) * x ^ 4 + (6 - 4 * i) * a * x ^ 2 - i * a ^ 2) / (2 * y * p2iD a i x) := by
    rw [hy2', hsc_num, hdx]; field_simp [h2, h4, h8, hy, hD, hDc]; ring
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold p2iX p2iY
    field_simp [hD]; unfold p2iD; ring_nf; simp only [hi, hi3, hi4, hi5, hi6, hon]; ring
  · rw [hsc, hx2]
    unfold p2iX
    field_simp [h2, h4, hy, hD]; unfold p2iD; ring_nf; simp only [hi, hi3, hi4, hon]; ring
  · rw [hsc, hy2', hx2]
    unfold p2iY
    field_simp [h2, h4, h8, hy, hD]; unfold p2iD; ring_nf; simp only [hi, hi3, hi4, hi5, hi6, hon, hy4]; ring

end B47E_2
