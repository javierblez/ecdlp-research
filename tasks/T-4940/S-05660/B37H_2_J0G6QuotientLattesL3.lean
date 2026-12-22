import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B37H_2

def kappa {F : Type*} [Field F] (P : F × F) : F := P.1 ^ 3

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let s := (3 * P.1 ^ 2) / (2 * P.2)
  let x3 := s ^ 2 - 2 * P.1
  (x3, s * (P.1 - x3) - P.2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let s := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := s ^ 2 - P.1 - Q.1
  (x3, s * (P.1 - x3) - P.2)

def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

/-- `j = 0` degree-9 `G_6`-quotient Lattès tripling map on `E_b / G_6 ≅ ℙ^1` (`t = x^3`). -/
def lattes3 {F : Type*} [Field F] (b t : F) : F :=
  (t ^ 3 - 96 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) ^ 3 / (729 * t ^ 2 * (t + 4 * b) ^ 6)

/-- `j = 0` Degree-9 `G_6`-Quotient Lattès Tripling Descent `κ(P + [2]P) = L_3(κ(P))` &
    Sextic-Twist Scale Equivariance Theorem over ANY `Field F` (`2 ≠ 0, 3 ≠ 0`). -/
theorem j0_g6_quotient_lattes_l3_descent_and_equivariance {F : Type*} [Field F]
    (b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ≠ 0 → x ^ 3 + 4 * b ≠ 0 →
      kappa (j0Add (x, y) (j0Dbl (x, y))) = lattes3 b (kappa (x, y))) ∧
    (∀ u t : F, u ≠ 0 →
      lattes2 (u ^ 6 * b) (u ^ 6 * t) = u ^ 6 * lattes2 b t ∧
      lattes3 (u ^ 6 * b) (u ^ 6 * t) = u ^ 6 * lattes3 b t) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 3 ^ 6 by ring]; exact pow_ne_zero 6 h3
  constructor
  · intro x y hon hy hx h3t
    unfold kappa j0Add j0Dbl lattes3; dsimp only
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h2 h3
    set x2 := (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x
    set y2 := 3 * x ^ 2 / (2 * y) * (x - x2) - y
    have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
    have hx2_eq : x2 = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
      dsimp only [x2]; field_simp [h2, h4, hy]
      ring_nf; simp only [hon]; ring
    have hsub : x - x2 = 3 * x * (x ^ 3 + 4 * b) / (4 * y ^ 2) := by
      rw [hx2_eq]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
    have hdx : x2 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) := by
      rw [hx2_eq]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
    have hy2_eq : y2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
      dsimp only [y2]; rw [hsub]; field_simp [h2, h4, h8, hy]
      ring_nf; simp only [hy4]; ring
    have hdy : y2 - y = (-7 * x ^ 6 + 4 * b * x ^ 3 - 16 * b ^ 2) / (8 * y ^ 3) := by
      rw [hy2_eq]; field_simp [h8, hy]
      ring_nf; simp only [hy4]; ring
    have hslope : (y2 - y) / (x2 - x) =
        (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
      rw [hdy, hdx]; field_simp [h2, h3, h4, h6, h8, hx, hy, h3t]; ring
    have hx3_eq : ((y2 - y) / (x2 - x)) ^ 2 - x - x2 =
        (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) / (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
      rw [hslope, hx2_eq]
      field_simp [h4, h6, h9, hx, hy, h3t]
      ring_nf; simp only [hon]; ring
    rw [hx3_eq]
    field_simp [h9, h729, hx, h3t]; ring
  · intro u t hu
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    unfold lattes2 lattes3
    constructor
    · by_cases hden : t + b = 0
      · have h1 : u ^ 6 * t + u ^ 6 * b = 0 := by rw [← mul_add, hden, mul_zero]
        rw [hden, h1]; simp
      · have h1 : u ^ 6 * t + u ^ 6 * b ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hu6 hden
        have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
        field_simp [h64, hden, h1]
    · by_cases hden : t ^ 2 * (t + 4 * b) ^ 6 = 0
      · have h1 : (u ^ 6 * t) ^ 2 * (u ^ 6 * t + 4 * (u ^ 6 * b)) ^ 6 = 0 := by
          calc (u ^ 6 * t) ^ 2 * (u ^ 6 * t + 4 * (u ^ 6 * b)) ^ 6
              = (u ^ 6) ^ 8 * (t ^ 2 * (t + 4 * b) ^ 6) := by ring
            _ = 0 := by rw [hden, mul_zero]
        rw [mul_assoc (729 : F), h1, mul_assoc (729 : F), hden]; simp
      · have ht0 : t ≠ 0 := fun h0 => hden (by rw [h0]; ring)
        have ht4 : t + 4 * b ≠ 0 := fun h0 => hden (by rw [h0]; ring)
        have ht4' : u ^ 6 * t + 4 * (u ^ 6 * b) ≠ 0 := by
          have : u ^ 6 * t + 4 * (u ^ 6 * b) = u ^ 6 * (t + 4 * b) := by ring
          rw [this]; exact mul_ne_zero hu6 ht4
        field_simp [h729, ht0, ht4, ht4', hu6]

end B37H_2
