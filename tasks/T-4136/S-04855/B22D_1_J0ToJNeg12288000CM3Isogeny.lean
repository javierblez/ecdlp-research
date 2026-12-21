import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B22D_1

/-- Descending 3-isogeny `φ_3 : E_{-2c^3} (j = 0, D = -3) → E'_c (j = -12288000, D = -27)`
    from the non-CM 3-torsion kernel `x0 = 2*c` (`x0^3 + 4*b = 0`, `vQ = 24*c^2`, `uQ = 24*c^3`). -/
def phi3Desc {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 - 2 * c
  (P.1 + 24 * c ^ 2 / d + 24 * c ^ 3 / d ^ 2,
   P.2 * (1 - 24 * c ^ 2 / d ^ 2 - 48 * c ^ 3 / d ^ 3))

/-- Classical CM Volcano Descending 3-Isogeny Theorem (`j = 0 → j = -12288000`, `D = -3 → D = -27`)
    over ANY `Field F` (`2, 3 ≠ 0`):
    1. Non-CM 3-torsion kernel `x0 = 2*c` solves `x0^3 + 4*(-2*c^3) = 0`.
    2. `φ_3(x, y)` lies EXACTLY on `E'_c : Y^2 = X^3 - 120*c^2*X - 506*c^3`.
    3. Exact discriminant `Δ(E'_c) = 972*c^6 ≠ 0` AND universal `j`-invariant
       `j(E'_c) = -12288000 = -2^15 * 3 * 5^3` (root of `H_{-27}(X) = X + 12288000`!). -/
theorem cm_3isogeny_j0_to_j_neg12288000 {F : Type*} [Field F] (c x y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hc : c ≠ 0)
    (hpt : y ^ 2 = x ^ 3 - 2 * c ^ 3) (hd : x - 2 * c ≠ 0) :
    let Ap : F := -120 * c ^ 2
    let Bp : F := -506 * c ^ 3
    let Δ' : F := 4 * Ap ^ 3 + 27 * Bp ^ 2
    let Q := phi3Desc c (x, y)
    ((2 * c) ^ 3 + 4 * (-2 * c ^ 3) = 0) ∧
    (Q.2 ^ 2 = Q.1 ^ 3 + Ap * Q.1 + Bp) ∧
    (Δ' = 972 * c ^ 6) ∧
    (1728 * (4 * Ap ^ 3) / Δ' = -12288000) := by
  dsimp only
  have h972 : (972 : F) ≠ 0 := by
    rw [show (972 : F) = 2 ^ 2 * 3 ^ 5 by ring]
    exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 5 h3)
  have hΔ : 4 * (-120 * c ^ 2) ^ 3 + 27 * (-506 * c ^ 3) ^ 2 = 972 * c ^ 6 := by ring
  refine ⟨by ring, ?_, hΔ, ?_⟩
  · unfold phi3Desc; dsimp only
    set d := x - 2 * c
    have hd' : d ≠ 0 := hd
    field_simp
    dsimp only [d]
    rw [hpt]; ring
  · rw [hΔ]; field_simp; ring

end B22D_1
