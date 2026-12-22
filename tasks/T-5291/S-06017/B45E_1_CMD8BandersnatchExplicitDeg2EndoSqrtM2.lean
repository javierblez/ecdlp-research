import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B45E_1

def phiS2X {F : Type*} [Field F] (x : F) : F := -(x ^ 2 + 4 * x + 2) / (2 * x)
def phiS2Y {F : Type*} [Field F] (s x y : F) : F := s * y * (x ^ 2 - 2) / (4 * x ^ 2)

/-- Class-Number-1 CM Curve `D = -8` (`j = 8000`, `y^2 = x^3 + 4*x^2 + 2*x`, Bandersnatch CM Family)
    Explicit Degree-2 CM Self-Endomorphism `φ_{√-2}` & Exact `φ_{√-2}^2 = [-2]` over ANY `Field F`. -/
theorem cm_d8_j8000_explicit_deg2_endo_sqrtm2 {F : Type*} [Field F]
    (s x y : F) (hs : s ^ 2 = -2) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hon : y ^ 2 = x ^ 3 + 4 * x ^ 2 + 2 * x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hq : x ^ 2 + 4 * x + 2 ≠ 0) :
    let A : F := -10 / 3
    let B : F := 56 / 27
    let x1 := phiS2X x
    let y1 := phiS2Y s x y
    let lam := (3 * x ^ 2 + 8 * x + 2) / (2 * y)
    let xDbl := lam ^ 2 - 4 - 2 * x
    let yDbl := lam * (x - xDbl) - y
    (4 * A ^ 3 + 27 * B ^ 2 = -32 ∧ 1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) = 8000) ∧
    (y1 ^ 2 = x1 ^ 3 + 4 * x1 ^ 2 + 2 * x1) ∧
    (phiS2X x1 = xDbl ∧ phiS2Y s x1 y1 = -yDbl) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by ring]; exact pow_ne_zero 4 h2
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have h32p : (32 : F) ≠ 0 := by rw [show (32 : F) = 2 ^ 5 by ring]; exact pow_ne_zero 5 h2
  have h32 : (-32 : F) ≠ 0 := neg_ne_zero.mpr h32p
  have hx1_ne : phiS2X x ≠ 0 := by
    unfold phiS2X; exact div_ne_zero (neg_ne_zero.mpr hq) (mul_ne_zero h2 hx)
  have hy4 : y ^ 4 = (x ^ 3 + 4 * x ^ 2 + 2 * x) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
  dsimp only
  have hΔ : 4 * (-10 / 3 : F) ^ 3 + 27 * (56 / 27 : F) ^ 2 = -32 := by
    field_simp [h3, h27]; ring
  have hq' : 2 + x * 4 + x ^ 2 ≠ 0 := by
    rwa [show 2 + x * 4 + x ^ 2 = x ^ 2 + 4 * x + 2 by ring]
  have hq2' : 4 + x * 16 + x ^ 2 * 20 + x ^ 3 * 8 + x ^ 4 ≠ 0 := by
    rw [show 4 + x * 16 + x ^ 2 * 20 + x ^ 3 * 8 + x ^ 4 = (x ^ 2 + 4 * x + 2) ^ 2 by ring]
    exact pow_ne_zero 2 hq
  refine ⟨⟨hΔ, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [hΔ]; field_simp [h3, h27, h32, h32p]; ring
  · unfold phiS2X phiS2Y
    field_simp [h2, h4, h8, h16, hx]
    ring_nf; simp only [hs, hon]; field_simp [h2, h4, h8, h16]; ring
  · unfold phiS2X
    field_simp [h2, h4, h8, hx, hy, hq, hx1_ne]
    ring_nf; simp only [hon]; field_simp [h2, h4, h8, hq, hq']; ring
  · unfold phiS2X phiS2Y
    field_simp [h2, h4, h8, h16, hx, hy, hq, hx1_ne]
    ring_nf; simp only [hs, hon, hy4]; field_simp [h2, h4, h8, h16, hq, hq', hq2']; ring

end B45E_1
