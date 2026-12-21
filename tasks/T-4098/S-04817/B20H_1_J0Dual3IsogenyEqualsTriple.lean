import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B20H_1

/-- `j = 0` CM 3-isogeny `φ_3 : E_b → E_{-27b}` (kernel `{O, (0, ±√b)}`, action of `√(-3)`). -/
def phi3 {F : Type*} [Field F] (b : F) (P : F × F) : F × F :=
  ((P.1 ^ 3 + 4 * b) / P.1 ^ 2, P.2 * (P.1 ^ 3 - 8 * b) / P.1 ^ 3)

/-- Dual `j = 0` CM 3-isogeny `φ̂_3 : E_{-27b} → E_b` (action of `-√(-3)`). -/
def phi3Dual {F : Type*} [Field F] (b : F) (Q : F × F) : F × F :=
  ((Q.1 ^ 3 - 108 * b) / (9 * Q.1 ^ 2), Q.2 * (Q.1 ^ 3 + 216 * b) / (27 * Q.1 ^ 3))

/-- Exact `j = 0` CM 3-Isogeny Duality & Tripling Theorem (`φ̂_3 ∘ φ_3 = [3]`) over ANY field `F`
    with `char(F) ≠ 2, 3`:
    1. `φ_3(x, y)` lies on `E_{-27b} : Y^2 = X^3 - 27*b` and commutes with `φ(x, y) = (β*x, y)` (`β^3 = 1`).
    2. `φ̂_3(X, Y)` maps `E_{-27b}` back onto `E_b : y^2 = x^3 + b`.
    3. Composing `φ̂_3(φ_3(x, y))` yields the EXACT affine tripling `[3](x, y)` from Jacobian tripling
       `X3 / Z3^2` and `Y3 / Z3^3` (proving `(-√-3) * (√-3) = 3` directly on rational functions!). -/
theorem j0_dual_3isogeny_eq_triple {F : Type*} [Field F] (b β x y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hpt : y ^ 2 = x ^ 3 + b) (hβ : β ^ 3 = 1)
    (hx : x ≠ 0) (h3tor : x ^ 3 + 4 * b ≠ 0) :
    let Q := phi3 b (x, y)
    let R := phi3Dual b Q
    let M := 3 * x ^ 2
    let E := 12 * x * y ^ 2 - 9 * x ^ 4
    let T := 16 * y ^ 4
    let U := 2 * M * E - T
    let X3 := 4 * (x * E ^ 2 - 4 * y ^ 2 * U)
    let Y3 := 8 * y * (U * (T - U) - E ^ 3)
    let Z3 := 2 * E
    (Q.2 ^ 2 = Q.1 ^ 3 - 27 * b) ∧
    (phi3 b (β * x, y) = (β * Q.1, Q.2)) ∧
    (R.2 ^ 2 = R.1 ^ 3 + b) ∧
    (R = (X3 / Z3 ^ 2, Y3 / Z3 ^ 3)) := by
  dsimp only
  have hQon : (phi3 b (x, y)).2 ^ 2 = (phi3 b (x, y)).1 ^ 3 - 27 * b := by
    unfold phi3; dsimp only
    field_simp
    rw [hpt]; ring
  have hcm : phi3 b (β * x, y) = (β * (phi3 b (x, y)).1, (phi3 b (x, y)).2) := by
    unfold phi3; dsimp only
    have hβne : β ≠ 0 := fun h0 => by rw [h0] at hβ; norm_num at hβ
    apply Prod.ext
    · field_simp; rw [hβ]; ring
    · field_simp; rw [hβ]; ring
  have hQ1ne : (phi3 b (x, y)).1 ≠ 0 := by
    unfold phi3; dsimp only
    exact div_ne_zero h3tor (pow_ne_zero 2 hx)
  have hRon : (phi3Dual b (phi3 b (x, y))).2 ^ 2 = (phi3Dual b (phi3 b (x, y))).1 ^ 3 + b := by
    unfold phi3Dual; dsimp only
    set X := (phi3 b (x, y)).1
    set Y := (phi3 b (x, y)).2
    have h27 : (27 : F) ≠ 0 := by
      have : (27 : F) = 3 ^ 3 := by ring
      rw [this]; exact pow_ne_zero 3 h3
    have h9 : (9 : F) ≠ 0 := by
      have : (9 : F) = 3 ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 h3
    field_simp
    rw [hQon]; ring
  refine ⟨hQon, hcm, hRon, ?_⟩
  -- Prove exact equality `phi3Dual(phi3(x, y)) = (X3 / Z3^2, Y3 / Z3^3)`!
  have hE : 12 * x * y ^ 2 - 9 * x ^ 4 = 3 * x * (x ^ 3 + 4 * b) := by
    rw [hpt]; ring
  have hEne : 12 * x * y ^ 2 - 9 * x ^ 4 ≠ 0 := by
    rw [hE]; exact mul_ne_zero (mul_ne_zero h3 hx) h3tor
  have hZ3ne : 2 * (12 * x * y ^ 2 - 9 * x ^ 4) ≠ 0 := mul_ne_zero h2 hEne
  have h9ne : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h3
  have h27ne : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h3
  unfold phi3Dual phi3; dsimp only
  have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
  have hX3 : 4 * (x * (12 * x * y ^ 2 - 9 * x ^ 4) ^ 2 -
      4 * y ^ 2 * (2 * (3 * x ^ 2) * (12 * x * y ^ 2 - 9 * x ^ 4) - 16 * y ^ 4)) =
      4 * ((x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6) := by
    rw [hy4, hpt]; ring
  have hY3 : 8 * y * ((2 * (3 * x ^ 2) * (12 * x * y ^ 2 - 9 * x ^ 4) - 16 * y ^ 4) *
        (16 * y ^ 4 - (2 * (3 * x ^ 2) * (12 * x * y ^ 2 - 9 * x ^ 4) - 16 * y ^ 4)) -
        (12 * x * y ^ 2 - 9 * x ^ 4) ^ 3) =
      8 * y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) := by
    rw [hy4, hpt]; ring
  apply Prod.ext
  · rw [hX3, hE]
    field_simp
    ring
  · rw [hY3, hE]
    field_simp
    ring

end B20H_1
