import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B32F_1

def phi2 {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 + c
  (P.1 + 3 * c ^ 2 / d, P.2 * (1 - 3 * c ^ 2 / d ^ 2))

def psi3 {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let b := c ^ 3
  ((P.1 ^ 3 + 4 * b) / P.1 ^ 2, P.2 * (P.1 ^ 3 - 8 * b) / P.1 ^ 3)

def phi3_54 {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 - 3 * c
  (P.1 + 24 * c ^ 2 / d + 16 * c ^ 3 / d ^ 2,
   P.2 * (1 - 24 * c ^ 2 / d ^ 2 - 32 * c ^ 3 / d ^ 3))

/-- Exact Commuting `2`-Isogeny + `3`-Isogeny Square on `j = 0 ↔ j = 54000` (`D = -3 ↔ D = -12`)
    Theorem over ANY `Field F`: `φ_3'(φ_2(P)) = φ_2(-3*c)(ψ_3(P))` literally on the nose! -/
theorem j0_commuting_2_and_3_isogeny_square {F : Type*} [Field F] (c x y : F)
    (hx : x ≠ 0) (hxc : x + c ≠ 0) (hx2c : x - 2 * c ≠ 0)
    (hon : y ^ 2 = x ^ 3 + c ^ 3) :
    (phi3_54 c (phi2 c (x, y)) = phi2 (-3 * c) (psi3 c (x, y))) ∧
    (let (X, Y) := phi2 (-3 * c) (psi3 c (x, y))
     Y ^ 2 = X ^ 3 - 135 * c ^ 2 * X - 594 * c ^ 3) ∧
    (1728 * 4 * (-135 * c ^ 2) ^ 3 = 54000 * (4 * (-135 * c ^ 2) ^ 3 + 27 * (-594 * c ^ 3) ^ 2)) := by
  dsimp only
  have hden1 : x + 3 * c ^ 2 / (x + c) - 3 * c = (x - 2 * c) * x / (x + c) := by
    set d1 := x + c
    have hd1 : d1 ≠ 0 := hxc
    field_simp [hd1]; dsimp only [d1]; ring
  have hden2 : (x ^ 3 + 4 * c ^ 3) / x ^ 2 + -3 * c = (x + c) * (x - 2 * c) ^ 2 / x ^ 2 := by
    field_simp [hx]; ring
  refine ⟨?_, ?_, by ring⟩
  · unfold phi3_54 phi2 psi3; dsimp only
    rw [hden1, hden2]
    set d1 := x + c
    set d2 := x - 2 * c
    have hd1 : d1 ≠ 0 := hxc
    have hd2 : d2 ≠ 0 := hx2c
    apply Prod.ext <;> dsimp only
    · field_simp [hx, hd1, hd2]; dsimp only [d1, d2]; ring
    · field_simp [hx, hd1, hd2]; dsimp only [d1, d2]; ring
  · have hpsi : (psi3 c (x, y)).2 ^ 2 = (psi3 c (x, y)).1 ^ 3 + (-3 * c) ^ 3 := by
      unfold psi3; dsimp only
      field_simp [hx]; rw [hon]; ring
    have hne : (psi3 c (x, y)).1 + (-3 * c) ≠ 0 := by
      unfold psi3; dsimp only
      rw [hden2]
      exact div_ne_zero (mul_ne_zero hxc (pow_ne_zero 2 hx2c)) (pow_ne_zero 2 hx)
    unfold phi2; dsimp only
    set X1 := (psi3 c (x, y)).1
    set Y1 := (psi3 c (x, y)).2
    set d3 := X1 + -3 * c
    have hd3 : d3 ≠ 0 := hne
    field_simp [hd3]
    rw [hpsi]; dsimp only [d3]; ring

end B32F_1
