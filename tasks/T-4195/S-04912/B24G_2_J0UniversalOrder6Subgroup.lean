import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B24G_2

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Universal Cyclic Order-6 Subgroup Theorem (`ℤ/6ℤ`) on `E_{c^6} : y^2 = x^3 + c^6` over ANY
    `Field F` (`2, 3 ≠ 0`, `c ≠ 0`):
    for `P = (2*c^2, 3*c^3)`:
    1. `P` lies on `E_{c^6}`.
    2. `[2]P = (0, c^3)` (exact CM 3-torsion!).
    3. `[3]P = P + [2]P = (-c^2, 0)` (exact 2-torsion!).
    4. `[4]P = [2]([2]P) = (0, -c^3) = -[2]P` (so `P` generates all 6 points of `ℤ/6ℤ`!). -/
theorem j0_universal_cyclic_order6_subgroup {F : Type*} [Field F] (c : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hc : c ≠ 0) :
    let P : F × F := (2 * c ^ 2, 3 * c ^ 3)
    let P2 := j0Dbl P
    let P3 := j0Add P P2
    let P4 := j0Dbl P2
    (P.2 ^ 2 = P.1 ^ 3 + c ^ 6) ∧
    (P2 = (0, c ^ 3)) ∧
    (P3 = (-c ^ 2, 0)) ∧
    (P4 = (0, -c ^ 3)) := by
  dsimp only
  have hP2 : j0Dbl (2 * c ^ 2, 3 * c ^ 3) = (0, c ^ 3) := by
    unfold j0Dbl; dsimp only
    apply Prod.ext <;> (field_simp; ring)
  refine ⟨by ring, hP2, ?_, ?_⟩
  · rw [hP2]
    unfold j0Add; dsimp only
    have hlam : (c ^ 3 - 3 * c ^ 3) / (0 - 2 * c ^ 2) = c := by
      have hden : (0 : F) - 2 * c ^ 2 = -(2 * c ^ 2) := by ring
      rw [hden]
      have hne : -(2 * c ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2 (pow_ne_zero 2 hc))
      rw [div_eq_iff hne]; ring
    rw [hlam]
    apply Prod.ext <;> ring
  · rw [hP2]
    unfold j0Dbl; dsimp only
    apply Prod.ext <;> (field_simp; ring)

end B24G_2
