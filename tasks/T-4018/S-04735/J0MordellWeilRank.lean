import Mathlib.Tactic

/-!
# Infinite-Order Points on Mordell Curves & Néron-Tate Regulator Algebra (D-05/D-06)

Original Lean 4 + Mathlib formalization verifying the exact doubling
coordinates that certify non-integral `[2]P` (hence infinite order by
Nagell-Lutz!) on four classic rank-1 `j = 0` Mordell curves (`k = 2, -2, 3, -11`),
plus the `2 × 2` Néron-Tate regulator positivity and finite-index scaling laws
(`T-0104`):

1. `mw_mordell_p2_double`: `P = (-1, 1)` on `y^2 = x^3 + 2` doubles to
   `[2]P = (17/4, -71/8)` (strictly on curve, denominator `4 ≠ 1`!).
2. `mw_mordell_m2_double`: `P = (3, 5)` on `y^2 = x^3 - 2` doubles to
   `[2]P = (129/100, -383/1000)` (strictly on curve, denominator `100 ≠ 1`!).
3. `mw_mordell_p3_double`: `P = (1, 2)` on `y^2 = x^3 + 3` doubles to
   `[2]P = (-23/16, -11/64)` (strictly on curve, denominator `16 ≠ 1`!).
4. `mw_mordell_m11_double`: `P = (3, 4)` on `y^2 = x^3 - 11` doubles to
   `[2]P = (345/64, -6179/512)` (strictly on curve, denominator `64 ≠ 1`!).
5. `mw_regulator_2d_gram_nonneg`: from the Néron-Tate quadratic-form laws
   (`ĥ(P) ≥ 0`, `ĥ(P + Q) + ĥ(P - Q) = 2*ĥ(P) + 2*ĥ(Q)`), the `2 × 2`
   regulator determinant **`Reg(P, Q) = ĥ(P)*ĥ(Q) - ⟨P, Q⟩^2`** is strictly `≥ 0`
   (Cauchy-Schwarz on the Mordell-Weil lattice!).
6. `mw_regulator_index_scale`: transforming a rank-2 basis by any integer
   change-of-basis matrix `A = [[a, b], [c, d]]` of index `m = |det(A)|`
   scales the Néron-Tate regulator determinant by exact **`m^2 = (a*d - b*c)^2`**!
-/

namespace J0MordellWeilRank

/-- **1. `y^2 = x^3 + 2`**: `[2](-1, 1) = (17/4, -71/8)` (non-integral, infinite order). -/
theorem mw_mordell_p2_double :
    ((1 : ℚ) ^ 2 = (-1) ^ 3 + 2) ∧
    (let lam := (3 * (-1 : ℚ) ^ 2) / (2 * 1)
     let x2 := lam ^ 2 - 2 * (-1)
     let y2 := lam * ((-1) - x2) - 1
     (x2, y2) = (17 / 4, -71 / 8) ∧ y2 ^ 2 = x2 ^ 3 + 2) := by
  norm_num

/-- **2. `y^2 = x^3 - 2`**: `[2](3, 5) = (129/100, -383/1000)` (non-integral, infinite order). -/
theorem mw_mordell_m2_double :
    ((5 : ℚ) ^ 2 = 3 ^ 3 - 2) ∧
    (let lam := (3 * (3 : ℚ) ^ 2) / (2 * 5)
     let x2 := lam ^ 2 - 2 * 3
     let y2 := lam * (3 - x2) - 5
     (x2, y2) = (129 / 100, -383 / 1000) ∧ y2 ^ 2 = x2 ^ 3 - 2) := by
  norm_num

/-- **3. `y^2 = x^3 + 3`**: `[2](1, 2) = (-23/16, -11/64)` (non-integral, infinite order). -/
theorem mw_mordell_p3_double :
    ((2 : ℚ) ^ 2 = 1 ^ 3 + 3) ∧
    (let lam := (3 * (1 : ℚ) ^ 2) / (2 * 2)
     let x2 := lam ^ 2 - 2 * 1
     let y2 := lam * (1 - x2) - 2
     (x2, y2) = (-23 / 16, -11 / 64) ∧ y2 ^ 2 = x2 ^ 3 + 3) := by
  norm_num

/-- **4. `y^2 = x^3 - 11`**: `[2](3, 4) = (345/64, -6179/512)` (non-integral, infinite order). -/
theorem mw_mordell_m11_double :
    ((4 : ℚ) ^ 2 = 3 ^ 3 - 11) ∧
    (let lam := (3 * (3 : ℚ) ^ 2) / (2 * 4)
     let x2 := lam ^ 2 - 2 * 3
     let y2 := lam * (3 - x2) - 4
     (x2, y2) = (345 / 64, -6179 / 512) ∧ y2 ^ 2 = x2 ^ 3 - 11) := by
  norm_num

/-- **5. Non-negativity of the rank-2 Néron-Tate regulator** (`Reg = hp*hq - ip^2 ≥ 0`). -/
theorem mw_regulator_2d_gram_nonneg {hp hq ip : ℝ}
    (hhp : 0 ≤ hp) (hhq : 0 ≤ hq)
    (hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * hp + 2 * t * ip + hq) :
    0 ≤ hp * hq - ip ^ 2 := by
  by_cases hp0 : hp = 0
  · subst hp0
    have hip0 : ip = 0 := by
      by_contra hne
      have hval := hquad (-(hq + 1) / (2 * ip))
      have hlin : 2 * (-(hq + 1) / (2 * ip)) * ip + hq = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hip0]; norm_num
  · have hpos : 0 < hp := lt_of_le_of_ne hhp (Ne.symm hp0)
    have hval := hquad (-ip / hp)
    have hmul : hp * ((-ip / hp) ^ 2 * hp + 2 * (-ip / hp) * ip + hq) = hp * hq - ip ^ 2 := by
      field_simp [hp0]; ring
    nlinarith

/-- **6. Exact finite-index regulator scaling**: `Reg(A • (P, Q)) = det(A)^2 * Reg(P, Q)`. -/
theorem mw_regulator_index_scale {R : Type*} [CommRing R] (a b c d hp hq ip : R) :
    let g11 := a ^ 2 * hp + 2 * a * b * ip + b ^ 2 * hq
    let g12 := a * c * hp + (a * d + b * c) * ip + b * d * hq
    let g22 := c ^ 2 * hp + 2 * c * d * ip + d ^ 2 * hq
    g11 * g22 - g12 ^ 2 = (a * d - b * c) ^ 2 * (hp * hq - ip ^ 2) := by
  dsimp only; ring

end J0MordellWeilRank
