import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31E_1

def phi2Desc {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 + 7 * c
  (P.1 + 112 * c ^ 2 / d, P.2 * (1 - 112 * c ^ 2 / d ^ 2))

def phi2Asc {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 - 14 * c
  (P.1 - 7 * c ^ 2 / d, P.2 * (1 + 7 * c ^ 2 / d ^ 2))

def e7Dbl {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 - 35 * c ^ 2) / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

/-- Classical CM Volcano `2`-Isogeny `D = -7 (j = -3375) ↔ D = -28 (j = 16581375 = 255^3)` & Exact
    Round-Trip Duality `φ̂_2 ∘ φ_2 = [2]` Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem cm_volcano_d7_d28_and_dual_2isog {F : Type*} [Field F] (c x y : F)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hon : y ^ 2 = x ^ 3 - 35 * c ^ 2 * x + 98 * c ^ 3)
    (hd1 : x + 7 * c ≠ 0)
    (hd2 : (phi2Desc c (x, y)).1 - 14 * c ≠ 0) :
    (1728 * 4 * (-35 * c ^ 2) ^ 3 = (-3375) * (4 * (-35 * c ^ 2) ^ 3 + 27 * (98 * c ^ 3) ^ 2)) ∧
    (1728 * 4 * (-595 * c ^ 2) ^ 3 = (255 ^ 3) * (4 * (-595 * c ^ 2) ^ 3 + 27 * (5586 * c ^ 3) ^ 2)) ∧
    (let (X, Y) := phi2Desc c (x, y)
     Y ^ 2 = X ^ 3 - 595 * c ^ 2 * X + 5586 * c ^ 3) ∧
    (let (X', Y') := phi2Asc c (phi2Desc c (x, y))
     let (xd, yd) := e7Dbl c (x, y)
     Y' ^ 2 = X' ^ 3 - 560 * c ^ 2 * X' + 6272 * c ^ 3 ∧
     X' = 4 * xd ∧ Y' = 8 * yd) := by
  dsimp only
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  have hon1 : (phi2Desc c (x, y)).2 ^ 2 =
      (phi2Desc c (x, y)).1 ^ 3 - 595 * c ^ 2 * (phi2Desc c (x, y)).1 + 5586 * c ^ 3 := by
    unfold phi2Desc; dsimp only
    set d1 := x + 7 * c
    have hd1' : d1 ≠ 0 := hd1
    field_simp [hd1']; rw [hon]; dsimp only [d1]; ring
  have hsub : x + 112 * c ^ 2 / (x + 7 * c) - 14 * c = (x ^ 2 - 7 * c * x + 14 * c ^ 2) / (x + 7 * c) := by
    set d1 := x + 7 * c
    have hd1' : d1 ≠ 0 := hd1
    field_simp [hd1']; dsimp only [d1]; ring
  have hd2_simp : x ^ 2 - 7 * c * x + 14 * c ^ 2 ≠ 0 := by
    intro h0; apply hd2; unfold phi2Desc; dsimp only
    rw [hsub, h0]; simp
  have hX' : (phi2Asc c (phi2Desc c (x, y))).1 = 4 * (e7Dbl c (x, y)).1 := by
    unfold phi2Asc phi2Desc e7Dbl; dsimp only
    rw [hsub]
    set d1 := x + 7 * c
    set q := x ^ 2 - 7 * c * x + 14 * c ^ 2
    have hd1' : d1 ≠ 0 := hd1
    have hq : q ≠ 0 := hd2_simp
    field_simp [h2, h4, hy, hd1', hq]
    rw [hon]; dsimp only [d1, q]; ring
  have hY' : (phi2Asc c (phi2Desc c (x, y))).2 = 8 * (e7Dbl c (x, y)).2 := by
    unfold phi2Asc phi2Desc e7Dbl; dsimp only
    rw [hsub]
    set d1 := x + 7 * c
    set q := x ^ 2 - 7 * c * x + 14 * c ^ 2
    have hd1' : d1 ≠ 0 := hd1
    have hq : q ≠ 0 := hd2_simp
    field_simp [h2, h4, h8, hy, hd1', hq]
    have hy4 : y ^ 4 = (x ^ 3 - 35 * c ^ 2 * x + 98 * c ^ 3) ^ 2 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = _ := by rw [hon]
    ring_nf; simp only [hon, hy4]; dsimp only [d1, q]; ring
  refine ⟨by ring, by ring, hon1, ?_, hX', hY'⟩
  unfold phi2Asc; dsimp only
  set X := (phi2Desc c (x, y)).1
  set Y := (phi2Desc c (x, y)).2
  set d2 := X - 14 * c
  have hd2' : d2 ≠ 0 := hd2
  field_simp [hd2']
  rw [hon1]; dsimp only [d2]; ring

end B31E_1
