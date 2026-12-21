import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B21D_1

/-- Explicit 2-isogeny `φ_2 : E_{c^3} (j = 0) → E'_c (j = 54000)` with kernel `{O, (-c, 0)}`. -/
def phi2J0 {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  (P.1 + 3 * c ^ 2 / (P.1 + c), P.2 * (1 - 3 * c ^ 2 / (P.1 + c) ^ 2))

/-- Scaled dual 2-isogeny `φ̂_2 : E'_c (j = 54000) → E_{c^3} (j = 0)` with kernel `{O, (2*c, 0)}`. -/
def phi2J0Dual {F : Type*} [Field F] (c : F) (Q : F × F) : F × F :=
  ((Q.1 - 3 * c ^ 2 / (Q.1 - 2 * c)) / 4, Q.2 * (1 + 3 * c ^ 2 / (Q.1 - 2 * c) ^ 2) / 8)

/-- Exact affine doubling `[2](x, y)` on `j = 0` curve `y^2 = x^3 + c^3`. -/
def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Classical CM Volcano 2-Isogeny Theorem (`j = 0` → `j = 54000`) over ANY `Field F` (`2, 3 ≠ 0`):
    for EVERY `c ≠ 0` and `(x, y)` on `E_{c^3} : y^2 = x^3 + c^3` (`y ≠ 0, x + c ≠ 0`):
    1. `φ_2(x, y)` lies on `E'_c : Y^2 = X^3 - 15*c^2*X + 22*c^3`.
    2. Exact discriminant `4*(-15*c^2)^3 + 27*(22*c^3)^2 = -432*c^6 ≠ 0` AND
       `j(E'_c) = 1728 * 4*(-15*c^2)^3 / (4*(-15*c^2)^3 + 27*(22*c^3)^2) = 54000` (independent of `c`!).
    3. Dual return to `j = 0`: `φ̂_2(φ_2(x, y)) = [2](x, y)` identically! -/
theorem cm_2isogeny_j0_to_j54000 {F : Type*} [Field F] (c x y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hc : c ≠ 0)
    (hpt : y ^ 2 = x ^ 3 + c ^ 3) (hy : y ≠ 0) (hxc : x + c ≠ 0) :
    let Ap : F := -15 * c ^ 2
    let Bp : F := 22 * c ^ 3
    let Δ' : F := 4 * Ap ^ 3 + 27 * Bp ^ 2
    let Q := phi2J0 c (x, y)
    (Q.2 ^ 2 = Q.1 ^ 3 + Ap * Q.1 + Bp) ∧
    (Δ' = -432 * c ^ 6) ∧
    (1728 * (4 * Ap ^ 3) / Δ' = 54000) ∧
    (phi2J0Dual c Q = j0Dbl (x, y)) := by
  dsimp only
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  have h432 : (432 : F) ≠ 0 := by
    rw [show (432 : F) = 2 ^ 4 * 3 ^ 3 by ring]
    exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)
  have hΔ : 4 * (-15 * c ^ 2) ^ 3 + 27 * (22 * c ^ 3) ^ 2 = -432 * c ^ 6 := by ring
  have hΔne : 4 * (-15 * c ^ 2) ^ 3 + 27 * (22 * c ^ 3) ^ 2 ≠ 0 := by
    rw [hΔ]; exact mul_ne_zero (neg_ne_zero.mpr h432) (pow_ne_zero 6 hc)
  have hQon : (phi2J0 c (x, y)).2 ^ 2 =
      (phi2J0 c (x, y)).1 ^ 3 + (-15 * c ^ 2) * (phi2J0 c (x, y)).1 + 22 * c ^ 3 := by
    unfold phi2J0; dsimp only
    field_simp; rw [hpt]; ring
  have hj : 1728 * (4 * (-15 * c ^ 2) ^ 3) / (4 * (-15 * c ^ 2) ^ 3 + 27 * (22 * c ^ 3) ^ 2) = 54000 := by
    rw [hΔ]; field_simp; ring
  refine ⟨hQon, hΔ, hj, ?_⟩
  have hQshift : (phi2J0 c (x, y)).1 - 2 * c = y ^ 2 / (x + c) ^ 2 := by
    unfold phi2J0; dsimp only; field_simp; rw [hpt]; ring
  have hQshift_ne : (phi2J0 c (x, y)).1 - 2 * c ≠ 0 := by
    rw [hQshift]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hxc)
  unfold phi2J0Dual j0Dbl; dsimp only
  apply Prod.ext
  · rw [hQshift]; unfold phi2J0; dsimp only; field_simp; rw [hpt]; ring
  · rw [hQshift]; unfold phi2J0; dsimp only; field_simp
    have hy4 : y ^ 4 = (x ^ 3 + c ^ 3) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
    rw [hy4, hpt]; ring

end B21D_1
