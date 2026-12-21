import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B30D_2

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

/-- Exact `j = 0` `4`-Torsion Cube-Splitting Miracle & Doubling-to-`E[2]` Theorem over ANY
    `Field F` (`2 ≠ 0`) with `s^2 = 3` and `β^2 + β + 1 = 0`. -/
theorem j0_4torsion_cube_splitting {F : Type*} [Field F] (b c s β x y0 : F)
    (h2 : (2 : F) ≠ 0) (hs : s ^ 2 = 3) (hβ : β ^ 2 + β + 1 = 0)
    (hy0 : y0 ^ 2 = (-(1 + s) * c) ^ 3 + c ^ 3) (hy0ne : y0 ≠ 0) :
    (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = (x ^ 3 + (1 + s) ^ 3 * b) * (x ^ 3 + (1 - s) ^ 3 * b)) ∧
    (x ^ 6 + 20 * c ^ 3 * x ^ 3 - 8 * c ^ 6 =
      (x + (1 + s) * c) * (x + β * (1 + s) * c) * (x + β ^ 2 * (1 + s) * c) *
      (x + (1 - s) * c) * (x + β * (1 - s) * c) * (x + β ^ 2 * (1 - s) * c)) ∧
    (j0Dbl (-(1 + s) * c, y0) = (-c, 0)) := by
  have hs3 : s ^ 3 = 3 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 3 * s := by rw [hs]
  have hs4 : s ^ 4 = 9 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 3 ^ 2 := by rw [hs]
    _ = 9 := by ring
  have hβ3 : β ^ 3 = 1 := by
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hβ]
      _ = 1 := by ring
  have hcube : ∀ (z a : F), (z + a) * (z + β * a) * (z + β ^ 2 * a) = z ^ 3 + a ^ 3 := by
    intro z a
    calc (z + a) * (z + β * a) * (z + β ^ 2 * a)
        = z ^ 3 + (β ^ 2 + β + 1) * a * z ^ 2 + (β ^ 2 + β + 1) * β * a ^ 2 * z + β ^ 3 * a ^ 3 := by ring
      _ = z ^ 3 + 0 * a * z ^ 2 + 0 * β * a ^ 2 * z + 1 * a ^ 3 := by rw [hβ, hβ3]
      _ = z ^ 3 + a ^ 3 := by ring
  have hsplit : ∀ b' : F, x ^ 6 + 20 * b' * x ^ 3 - 8 * b' ^ 2 =
      (x ^ 3 + (1 + s) ^ 3 * b') * (x ^ 3 + (1 - s) ^ 3 * b') := by
    intro b'
    have hp : (1 + s) ^ 3 = 10 + 6 * s := by ring_nf; simp only [hs, hs3]; ring
    have hm : (1 - s) ^ 3 = 10 - 6 * s := by ring_nf; simp only [hs, hs3]; ring
    rw [hp, hm]; ring_nf; simp only [hs]; ring
  refine ⟨hsplit b, ?_, ?_⟩
  · calc x ^ 6 + 20 * c ^ 3 * x ^ 3 - 8 * c ^ 6
        = x ^ 6 + 20 * (c ^ 3) * x ^ 3 - 8 * (c ^ 3) ^ 2 := by ring
      _ = (x ^ 3 + ((1 + s) * c) ^ 3) * (x ^ 3 + ((1 - s) * c) ^ 3) := by rw [hsplit (c ^ 3)]; ring
      _ = ((x + (1 + s) * c) * (x + β * (1 + s) * c) * (x + β ^ 2 * (1 + s) * c)) *
          ((x + (1 - s) * c) * (x + β * (1 - s) * c) * (x + β ^ 2 * (1 - s) * c)) := by
            rw [← hcube x ((1 + s) * c), ← hcube x ((1 - s) * c)]; ring
      _ = _ := by ring
  · unfold j0Dbl; dsimp only
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    have h8 : (8 : F) ≠ 0 := by
      have : (8 : F) = 2 * 4 := by ring
      rw [this]; exact mul_ne_zero h2 h4
    have hx2 : (3 * (-(1 + s) * c) ^ 2 / (2 * y0)) ^ 2 - 2 * (-(1 + s) * c) = -c := by
      field_simp [h2, h4, hy0ne]
      rw [hy0]; ring_nf; simp only [hs, hs3, hs4]; ring
    apply Prod.ext
    · exact hx2
    · rw [hx2]
      field_simp [h2, hy0ne]
      rw [hy0]; ring_nf; simp only [hs3]; ring

end B30D_2
