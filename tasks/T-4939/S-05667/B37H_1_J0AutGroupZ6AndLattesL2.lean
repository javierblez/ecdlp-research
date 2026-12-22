import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B37H_1

def zeta6 {F : Type*} [Field F] (ω : F) (P : F × F) : F × F := (ω * P.1, -P.2)

def zetaIter {F : Type*} [Field F] (ω : F) : ℕ → F × F → F × F
  | 0, P => P
  | k + 1, P => zeta6 ω (zetaIter ω k P)

def kappa {F : Type*} [Field F] (P : F × F) : F := P.1 ^ 3

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let s := (3 * P.1 ^ 2) / (2 * P.2)
  let x3 := s ^ 2 - 2 * P.1
  (x3, s * (P.1 - x3) - P.2)

/-- `j = 0` degree-4 `G_6`-quotient Lattès doubling map on `E_b / G_6 ≅ ℙ^1` (`t = x^3`). -/
def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

/-- `j = 0` `Aut(E_b) ≅ ℤ/6ℤ` Cyclic Action, Exact `G_6`-Quotient Fiber Characterization &
    Degree-4 Lattès Doubling Descent Theorem over ANY `Field F` (`2 ≠ 0, ω^2 + ω + 1 = 0`). -/
theorem j0_aut_z6_fibers_and_lattes_l2 {F : Type*} [Field F]
    (b ω : F) (h2 : (2 : F) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ x y : F, (y ^ 2 = x ^ 3 + b → (-y) ^ 2 = (ω * x) ^ 3 + b) ∧
      zetaIter ω 6 (x, y) = (x, y) ∧ kappa (zeta6 ω (x, y)) = kappa (x, y)) ∧
    (∀ x1 y1 x2 y2 : F, y1 ^ 2 = x1 ^ 3 + b → y2 ^ 2 = x2 ^ 3 + b →
      (x1 ^ 3 = x2 ^ 3 ↔
        (x2, y2) = zetaIter ω 0 (x1, y1) ∨ (x2, y2) = zetaIter ω 1 (x1, y1) ∨
        (x2, y2) = zetaIter ω 2 (x1, y1) ∨ (x2, y2) = zetaIter ω 3 (x1, y1) ∨
        (x2, y2) = zetaIter ω 4 (x1, y1) ∨ (x2, y2) = zetaIter ω 5 (x1, y1))) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 →
      kappa (j0Dbl (x, y)) = lattes2 b (kappa (x, y))) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = (ω - 1) * 0 + 1 := by rw [hω]
      _ = 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · intro hon
      calc (-y) ^ 2 = y ^ 2 := by ring
        _ = x ^ 3 + b := hon
        _ = 1 * x ^ 3 + b := by ring
        _ = ω ^ 3 * x ^ 3 + b := by rw [hω3]
        _ = (ω * x) ^ 3 + b := by ring
    · simp only [zetaIter, zeta6]
      apply Prod.ext
      · calc ω * (ω * (ω * (ω * (ω * (ω * x))))) = (ω ^ 3) ^ 2 * x := by ring
          _ = 1 ^ 2 * x := by rw [hω3]
          _ = x := by ring
      · ring
    · unfold kappa zeta6; dsimp only
      calc (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
        _ = 1 * x ^ 3 := by rw [hω3]
        _ = x ^ 3 := one_mul _
  · intro x1 y1 x2 y2 hon1 hon2
    constructor
    · intro hx3
      have hfacX : (x2 - x1) * (x2 - ω * x1) * (x2 - ω ^ 2 * x1) = 0 := by
        calc (x2 - x1) * (x2 - ω * x1) * (x2 - ω ^ 2 * x1)
            = (x2 ^ 3 - x1 ^ 3) - (x2 ^ 2 * x1 - x2 * x1 ^ 2 * ω) * (ω ^ 2 + ω + 1) +
              x1 ^ 3 * (1 - ω ^ 3) := by ring
          _ = (x2 ^ 3 - x2 ^ 3) - (x2 ^ 2 * x1 - x2 * x1 ^ 2 * ω) * 0 + x1 ^ 3 * (1 - 1) := by
                rw [hx3, hω, hω3]
          _ = 0 := by ring
      have hfacY : (y2 - y1) * (y2 + y1) = 0 := by
        calc (y2 - y1) * (y2 + y1) = y2 ^ 2 - y1 ^ 2 := by ring
          _ = (x2 ^ 3 + b) - (x1 ^ 3 + b) := by rw [hon1, hon2]
          _ = x2 ^ 3 - x1 ^ 3 := by ring
          _ = 0 := by rw [hx3, sub_self]
      have hx_cases : x2 = x1 ∨ x2 = ω * x1 ∨ x2 = ω ^ 2 * x1 := by
        rcases mul_eq_zero.mp hfacX with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
      have hy_cases : y2 = y1 ∨ y2 = -y1 := by
        rcases mul_eq_zero.mp hfacY with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      have hz0 : zetaIter ω 0 (x1, y1) = (x1, y1) := rfl
      have hz1 : zetaIter ω 1 (x1, y1) = (ω * x1, -y1) := rfl
      have hz2 : zetaIter ω 2 (x1, y1) = (ω ^ 2 * x1, y1) := by
        simp only [zetaIter, zeta6]; apply Prod.ext <;> ring
      have hz3 : zetaIter ω 3 (x1, y1) = (x1, -y1) := by
        simp only [zetaIter, zeta6]; apply Prod.ext
        · calc ω * (ω * (ω * x1)) = ω ^ 3 * x1 := by ring
            _ = x1 := by rw [hω3, one_mul]
        · ring
      have hz4 : zetaIter ω 4 (x1, y1) = (ω * x1, y1) := by
        simp only [zetaIter, zeta6]; apply Prod.ext
        · calc ω * (ω * (ω * (ω * x1))) = ω ^ 3 * (ω * x1) := by ring
            _ = ω * x1 := by rw [hω3, one_mul]
        · ring
      have hz5 : zetaIter ω 5 (x1, y1) = (ω ^ 2 * x1, -y1) := by
        simp only [zetaIter, zeta6]; apply Prod.ext
        · calc ω * (ω * (ω * (ω * (ω * x1)))) = ω ^ 3 * (ω ^ 2 * x1) := by ring
            _ = ω ^ 2 * x1 := by rw [hω3, one_mul]
        · ring
      rw [hz0, hz1, hz2, hz3, hz4, hz5]
      rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (h | h | h | h | h | h) <;>
        (have hx := congrArg Prod.fst h; simp only [zetaIter, zeta6] at hx; rw [hx])
      · calc x1 ^ 3 = 1 * x1 ^ 3 := (one_mul _).symm
          _ = ω ^ 3 * x1 ^ 3 := by rw [hω3]
          _ = (ω * x1) ^ 3 := by ring
      · calc x1 ^ 3 = 1 ^ 2 * x1 ^ 3 := by ring
          _ = (ω ^ 3) ^ 2 * x1 ^ 3 := by rw [hω3]
          _ = (ω * (ω * x1)) ^ 3 := by ring
      · calc x1 ^ 3 = 1 ^ 3 * x1 ^ 3 := by ring
          _ = (ω ^ 3) ^ 3 * x1 ^ 3 := by rw [hω3]
          _ = (ω * (ω * (ω * x1))) ^ 3 := by ring
      · calc x1 ^ 3 = 1 ^ 4 * x1 ^ 3 := by ring
          _ = (ω ^ 3) ^ 4 * x1 ^ 3 := by rw [hω3]
          _ = (ω * (ω * (ω * (ω * x1)))) ^ 3 := by ring
      · calc x1 ^ 3 = 1 ^ 5 * x1 ^ 3 := by ring
          _ = (ω ^ 3) ^ 5 * x1 ^ 3 := by rw [hω3]
          _ = (ω * (ω * (ω * (ω * (ω * x1))))) ^ 3 := by ring
  · intro x y hon hy
    unfold kappa j0Dbl lattes2; dsimp only
    have hxb : x ^ 3 + b ≠ 0 := by rw [← hon]; exact pow_ne_zero 2 hy
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have h64 : (64 : F) ≠ 0 := by
      rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
    have hlin : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) := by
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
      field_simp [h2y, h4, hxb]
      rw [hon]; ring
    rw [hlin]
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
    field_simp [h64, h4, hxb]; ring

end B37H_1
