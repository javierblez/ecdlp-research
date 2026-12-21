import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B21C_2

/-- General short-Weierstrass Vélu 2-isogeny `φ_2 : E_{a,b} → E_{a-5t, b-7x0*t}` from 2-torsion `(x0, 0)`. -/
def velu2 {F : Type*} [Field F] (a x0 : F) (P : F × F) : F × F :=
  let t := 3 * x0 ^ 2 + a
  (P.1 + t / (P.1 - x0), P.2 * (1 - t / (P.1 - x0) ^ 2))

/-- Scaled dual 2-isogeny `φ̂_2 : E' → E_{a,b}` from the dual 2-torsion point `(-2*x0, 0)` on `E'`. -/
def velu2Dual {F : Type*} [Field F] (a x0 : F) (Q : F × F) : F × F :=
  let t' := -(3 * x0 ^ 2 + 4 * a)
  ((Q.1 + t' / (Q.1 + 2 * x0)) / 4, Q.2 * (1 - t' / (Q.1 + 2 * x0) ^ 2) / 8)

/-- Exact affine doubling `[2](x, y)` on `y^2 = x^3 + a*x + b`. -/
def affineDbl {F : Type*} [Field F] (a : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 + a) / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- General `(a, b)` Short-Weierstrass Vélu 2-Isogeny & Exact Dual Composition Theorem (`φ̂_2 ∘ φ_2 = [2]`)
    over ANY `Field F` (`2 ≠ 0`):
    for ANY curve `E : y^2 = x^3 + a*x + b` and ANY rational 2-torsion `(x0, 0)` (`x0^3 + a*x0 + b = 0`):
    1. `φ_2(x, y)` lies on `E' : Y^2 = X^3 + (a - 5*t)*X + (b - 7*x0*t)`.
    2. `(-2*x0, 0)` lies on `E'` (canonical dual 2-torsion!).
    3. `φ̂_2(φ_2(x, y)) = [2](x, y)` in BOTH `x` AND `y` coordinates identically! -/
theorem general_velu2_isogeny_and_dual_eq_dbl {F : Type*} [Field F] (a b x0 x y : F)
    (h2 : (2 : F) ≠ 0) (htor : x0 ^ 3 + a * x0 + b = 0)
    (hpt : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) (hx : x - x0 ≠ 0) :
    let t := 3 * x0 ^ 2 + a
    let Ap := a - 5 * t
    let Bp := b - 7 * x0 * t
    let Q := velu2 a x0 (x, y)
    (Q.2 ^ 2 = Q.1 ^ 3 + Ap * Q.1 + Bp) ∧
    ((-2 * x0) ^ 3 + Ap * (-2 * x0) + Bp = 0) ∧
    (velu2Dual a x0 Q = affineDbl a (x, y)) := by
  dsimp only
  have hb : b = -(x0 ^ 3 + a * x0) := eq_neg_of_add_eq_zero_right htor
  have hQon : (velu2 a x0 (x, y)).2 ^ 2 =
      (velu2 a x0 (x, y)).1 ^ 3 + (a - 5 * (3 * x0 ^ 2 + a)) * (velu2 a x0 (x, y)).1 +
        (b - 7 * x0 * (3 * x0 ^ 2 + a)) := by
    unfold velu2; dsimp only
    field_simp
    rw [hpt, hb]; ring
  have hdualTor : (-2 * x0) ^ 3 + (a - 5 * (3 * x0 ^ 2 + a)) * (-2 * x0) +
      (b - 7 * x0 * (3 * x0 ^ 2 + a)) = 0 := by
    rw [hb]; ring
  refine ⟨hQon, hdualTor, ?_⟩
  -- Miracle identity: `Q.1 + 2*x0 = y^2 / (x - x0)^2` (automatically nonzero since `y ≠ 0`!)
  have hQshift : (velu2 a x0 (x, y)).1 + 2 * x0 = y ^ 2 / (x - x0) ^ 2 := by
    unfold velu2; dsimp only
    field_simp
    rw [hpt, hb]; ring
  have hQshift_ne : (velu2 a x0 (x, y)).1 + 2 * x0 ≠ 0 := by
    rw [hQshift]
    exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  unfold velu2Dual affineDbl; dsimp only
  apply Prod.ext
  · rw [hQshift]
    unfold velu2; dsimp only
    field_simp
    rw [hpt, hb]; ring
  · rw [hQshift]
    unfold velu2; dsimp only
    field_simp
    have hy4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
    rw [hy4, hpt, hb]; ring

end B21C_2
