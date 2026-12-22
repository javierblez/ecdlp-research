import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B42A_2

def dikPhi3 {F : Type*} [Field F] (a x y : F) : F × F :=
  (x + 12 * a / x + 12 * a / x ^ 2, y * (1 - 12 * a / x ^ 2 - 24 * a / x ^ 3))

def dikPhi3Dual {F : Type*} [Field F] (a X Y : F) : F × F :=
  let d := X + 4 * a
  let v := 12 * a * (4 * a - 9)
  let u := -4 * a * (4 * a - 9) ^ 2
  ((X - 8 * a + v / d + u / d ^ 2) / 9, Y * (1 - v / d ^ 2 - 2 * u / d ^ 3) / 27)

def dik3Dbl {F : Type*} [Field F] (a x y : F) : F × F :=
  let s := (3 * x ^ 2 + 6 * a * x + 6 * a) / (2 * y)
  let x2 := s ^ 2 - 3 * a - 2 * x
  (x2, s * (x - x2) - y)

def dik3Add {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - 3 * a - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- Doche-Icart-Kohel (PKC 2006) `3`-Isogeny Oriented Curve Model `E_{3,a} : y^2 = x^3 + 3*a*(x + 1)^2`:
    Forward `φ_3`, Dual `φ̂_3`, and Exact Affine Tripling Factorization `φ̂_3 ∘ φ_3 = [3]` Theorem. -/
theorem doche_icart_kohel_3isogeny_model {F : Type*} [Field F] (a : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ x y : F, y ^ 2 = x ^ 3 + 3 * a * (x + 1) ^ 2 → x ≠ 0 →
      let (X, Y) := dikPhi3 a x y
      Y ^ 2 = X ^ 3 + 3 * a * X ^ 2 - 54 * a * X - 3 * a * (48 * a + 27)) ∧
    (∀ X Y : F, Y ^ 2 = X ^ 3 + 3 * a * X ^ 2 - 54 * a * X - 3 * a * (48 * a + 27) → X + 4 * a ≠ 0 →
      let (x', y') := dikPhi3Dual a X Y
      y' ^ 2 = x' ^ 3 + 3 * a * (x' + 1) ^ 2) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + 3 * a * (x + 1) ^ 2 → x ≠ 0 → y ≠ 0 →
      let (X, Y) := dikPhi3 a x y
      let (x2, y2) := dik3Dbl a x y
      X + 4 * a ≠ 0 → x2 ≠ x → dikPhi3Dual a X Y = dik3Add a x y x2 y2) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  refine ⟨?_, ?_, ?_⟩
  · intro x y hon hx
    unfold dikPhi3; dsimp only
    field_simp [hx]; ring_nf; simp only [hon]; ring
  · intro X Y hon hd
    unfold dikPhi3Dual; dsimp only
    set D := X + 4 * a
    have hD : D ≠ 0 := hd
    field_simp [h3, h9, h27, hD]
    dsimp only [D]
    ring_nf; simp only [hon]; ring
  · intro x y hon hx hy hd hne2
    have hy4 : y ^ 4 = (x ^ 3 + 3 * a * (x + 1) ^ 2) ^ 2 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
    have hX4 : x + 12 * a / x + 12 * a / x ^ 2 + 4 * a =
        (x ^ 3 + 4 * a * x ^ 2 + 12 * a * x + 12 * a) / x ^ 2 := by
      field_simp [hx]; ring
    set P3 := x ^ 3 + 4 * a * x ^ 2 + 12 * a * x + 12 * a
    have hP3 : P3 ≠ 0 := by
      intro h0
      have : x + 12 * a / x + 12 * a / x ^ 2 + 4 * a = 0 := by rw [hX4, h0]; simp
      exact hd this
    have hx2_eq : (dik3Dbl a x y).1 =
        (x ^ 4 - 12 * a * x ^ 2 - 24 * a * x) / (4 * y ^ 2) := by
      unfold dik3Dbl; dsimp only; field_simp [h2, h4, hy]; ring_nf; simp only [hon]; ring
    have hdx2 : (dik3Dbl a x y).1 - x = -3 * x * P3 / (4 * y ^ 2) := by
      rw [hx2_eq]; dsimp only [P3]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
    set S := 3 * x ^ 2 + 6 * a * x + 6 * a
    have hdy2 : (dik3Dbl a x y).2 - y = (3 * x * S * P3 - 16 * y ^ 4) / (8 * y ^ 3) := by
      unfold dik3Dbl; dsimp only
      have hsub : x - ((3 * x ^ 2 + 6 * a * x + 6 * a) / (2 * y)) ^ 2 + 3 * a + 2 * x =
          3 * x * P3 / (4 * y ^ 2) := by
        dsimp only [P3]; field_simp [h2, h4, hy]; ring_nf; simp only [hon]; ring
      have hsub' : x - (((3 * x ^ 2 + 6 * a * x + 6 * a) / (2 * y)) ^ 2 - 3 * a - 2 * x) =
          3 * x * P3 / (4 * y ^ 2) := by
        calc x - (((3 * x ^ 2 + 6 * a * x + 6 * a) / (2 * y)) ^ 2 - 3 * a - 2 * x)
            = x - ((3 * x ^ 2 + 6 * a * x + 6 * a) / (2 * y)) ^ 2 + 3 * a + 2 * x := by ring
          _ = 3 * x * P3 / (4 * y ^ 2) := hsub
      rw [hsub']; field_simp [h2, h4, h8, hy]; dsimp only [S, P3]; ring
    have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by ring]; exact mul_ne_zero h2 h3
    have hslope : ((dik3Dbl a x y).2 - y) / ((dik3Dbl a x y).1 - x) =
        -(3 * x * S * P3 - 16 * (x ^ 3 + 3 * a * (x + 1) ^ 2) ^ 2) / (6 * x * y * P3) := by
      rw [hdy2, hdx2, hy4]
      field_simp [h2, h3, h4, h6, h8, hx, hy, hP3]; ring
    show dikPhi3Dual a (dikPhi3 a x y).1 (dikPhi3 a x y).2 =
        dik3Add a x y (dik3Dbl a x y).1 (dik3Dbl a x y).2
    unfold dik3Add; dsimp only
    rw [hslope, hx2_eq]
    unfold dikPhi3Dual dikPhi3; dsimp only
    rw [hX4]
    apply Prod.ext
    · field_simp [h2, h3, h4, h6, h9, hx, hy, hP3]
      dsimp only [S, P3]; ring_nf; simp only [hon]; ring
    · field_simp [h2, h3, h4, h6, h9, h27, hx, hy, hP3]
      dsimp only [S, P3]; ring_nf; simp only [hon, hy4]; ring

end B42A_2
