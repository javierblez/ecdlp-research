import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B49H_2

def phiS3X {F : Type*} [Field F] (b x : F) : F := (x ^ 3 + 4 * b) / (-3 * x ^ 2)
def phiS3Y {F : Type*} [Field F] (b s x y : F) : F := y * (x ^ 3 - 8 * b) / (-3 * s * x ^ 3)
def latS3 {F : Type*} [Field F] (t : F) : F := (t + 4) ^ 3 / (-27 * t ^ 2)
def lat3 {F : Type*} [Field F] (t : F) : F :=
  (t ^ 3 - 96 * t ^ 2 + 48 * t + 64) ^ 3 / (729 * t ^ 2 * (t + 4) ^ 6)

/-- `j = 0` (`y^2 = x^3 + b`) Explicit Degree-9 CM Endomorphism Composition `φ_{√-3}^2 = [-3]` &
    Degree-9 Lattès Composition `L_{√-3}(L_{√-3}(t)) = L_3(t)` over ANY `Field F` (`2 ≠ 0, 3 ≠ 0, s^2 = -3`). -/
theorem j0_deg9_phi_sqrt3_sq_neg3_and_lattes {F : Type*} [Field F]
    (b s x y : F) (hs : s ^ 2 = -3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hon : y ^ 2 = x ^ 3 + b) (hx : x ≠ 0) (hy : y ≠ 0) (hx4 : x ^ 3 + 4 * b ≠ 0) :
    let x1 := phiS3X b x; let y1 := phiS3Y b s x y
    let x2 := phiS3X b x1; let y2 := phiS3Y b s x1 y1
    let s2 := 3 * x ^ 2 / (2 * y); let xd := s2 ^ 2 - 2 * x; let yd := s2 * (x - xd) - y
    let s3 := (yd - y) / (xd - x); let xt := s3 ^ 2 - x - xd; let yt := s3 * (x - xt) - y
    (x2 = xt ∧ y2 = -yt) ∧
    (∀ t : F, t ≠ 0 → t + 4 ≠ 0 → latS3 (latS3 t) = lat3 t) := by
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; exact h3 hs
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h2 h3
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 3 ^ 6 by ring]; exact pow_ne_zero 6 h3
  have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
  have hxd : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
    field_simp [h2, h4, hy]; rw [hon]; ring
  have hyd : 3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y =
      (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
    rw [hxd]; field_simp [h2, h4, h8, hy]; rw [hy4, hon]; ring
  have hdx : ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) - x = -3 * x * (x ^ 3 + 4 * b) / (4 * y ^ 2) := by
    rw [hxd]; field_simp [h4, hy]; rw [hon]; ring
  have hdy : (3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y) - y =
      -(7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (8 * y ^ 3) := by
    rw [hyd]; field_simp [h8, hy]; rw [hy4]; ring
  have hs3 : ((3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y) - y) /
      (((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) - x) =
      (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
    rw [hdy, hdx]; field_simp [h2, h3, h4, h6, h8, hx, hy, hx4]; ring
  have hphi2y : phiS3Y b s (phiS3X b x) (phiS3Y b s x y) =
      -y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) / (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by
    unfold phiS3Y phiS3X
    set D := x ^ 3 + 4 * b
    field_simp [h3, h27, hs_ne, hx, hx4]
    rw [show s ^ 2 = -3 from hs]; ring
  have hyt_eq : -((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) *
      (x - (((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b))) ^ 2 - x -
        x * (x ^ 3 - 8 * b) / (4 * y ^ 2))) - y) =
      -y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) / (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by
    have hden : 216 * x ^ 3 * y ^ 3 * (x ^ 3 + 4 * b) ^ 3 ≠ 0 := by
      have h216 : (216 : F) ≠ 0 := by rw [show (216 : F) = 8 * 27 by ring]; exact mul_ne_zero h8 h27
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h216 (pow_ne_zero 3 hx)) (pow_ne_zero 3 hy)) (pow_ne_zero 3 hx4)
    have h216 : (216 : F) ≠ 0 := by rw [show (216 : F) = 8 * 27 by ring]; exact mul_ne_zero h8 h27
    have hxt : ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b))) ^ 2 - x -
        x * (x ^ 3 - 8 * b) / (4 * y ^ 2) =
        (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) / (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
      set D := x ^ 3 + 4 * b
      field_simp [h2, h3, h4, h6, h9, hx, hy, hx4]
      dsimp only [D]; rw [hon]; ring
    rw [hxt]
    set D := x ^ 3 + 4 * b
    field_simp [h2, h3, h6, h9, h27, hx, hy, hx4]
    dsimp only [D]; rw [hon]; ring
  dsimp only
  refine ⟨?_, ?_⟩
  · constructor
    · unfold phiS3X; rw [hs3, hxd]
      field_simp [h2, h3, h4, h6, h9, hx, hy, hx4]; rw [hon]; ring
    · rw [hs3, hxd, hphi2y, hyt_eq]
  · intro t ht ht4
    unfold latS3 lat3
    field_simp [h27, h729, ht, ht4]; ring

end B49H_2
