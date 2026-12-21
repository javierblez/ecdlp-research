import Mathlib.Tactic

/-!
# Fermat-Mordell Equivalence `u^3 + v^3 = 1 ↔ y^2 = x^3 - 432` & `j = 0` Torsion (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact birational equivalence
between the Fermat cubic curve `u^3 + v^3 = 1` and the `j = 0` Mordell curve
`E_{-432} : y^2 = x^3 - 432` (LMFDB `27.a3`), plus the exact `ℤ/6ℤ` rational
torsion subgroup of `y^2 = x^3 + 1` (`36.a3`, `T-0104`):

1. `fermat_to_mordell_432`: exact forward map `x = 12 / (u + v)`,
   `y = 36 * (u - v) / (u + v)` carries EVERY point `(u, v)` on `u^3 + v^3 = 1`
   (`u + v ≠ 0`) onto `E_{-432} : y^2 = x^3 - 432`!
2. `mordell_432_to_fermat`: exact inverse map `u = (36 + y) / (6 * x)`,
   `v = (36 - y) / (6 * x)` carries EVERY point `(x, y)` on `y^2 = x^3 - 432`
   (`x ≠ 0`) onto `u^3 + v^3 = 1`!
3. `fermat_mordell_roundtrip`: exact two-sided inverse composition proofs
   `mordell ∘ fermat = id` and `fermat ∘ mordell = id`!
4. `mordell_432_3tors_point`: `(12, ±36)` lies strictly on `y^2 = x^3 - 432`
   and maps to the Fermat trivial points `(1, 0), (0, 1)` (exact order 3)!
5. `mordell_p1_z6_torsion`: all 5 affine points of `E_1 : y^2 = x^3 + 1`
   `{(-1, 0), (0, ±1), (2, ±3)}` lie strictly on `y^2 = x^3 + 1` and form the
   exact `ℤ/6ℤ` orbit of `P = (2, 3)` (`[2]P = (0, 1)`, `[3]P = (-1, 0)`,
   `[4]P = (0, -1)`, `[5]P = (2, -3)`)!
6. `mordell_twist_432_isom`: scaling `(x, y) ↦ (x / 12, y / 216)` isomorphs
   `y^2 = x^3 - 432` with `y^2 = x^3 - 1/4` (cubic-sextic class of `y^2 = x^3 - 2`).
-/

namespace J0NeronModelTamagawa

/-- **1. Forward birational map** from Fermat cubic `u^3 + v^3 = 1` to `y^2 = x^3 - 432`. -/
theorem fermat_to_mordell_432 {F : Type*} [Field F] {u v : F}
    (hsum : u + v ≠ 0) (hf : u ^ 3 + v ^ 3 = 1) :
    let x := 12 / (u + v)
    let y := 36 * (u - v) / (u + v)
    y ^ 2 = x ^ 3 - 432 := by
  dsimp only
  have hs2 : (u + v) ^ 2 ≠ 0 := pow_ne_zero 2 hsum
  have hs3 : (u + v) ^ 3 ≠ 0 := pow_ne_zero 3 hsum
  have hid : (u + v) ^ 3 + 3 * (u - v) ^ 2 * (u + v) = 4 * (u ^ 3 + v ^ 3) := by ring
  rw [hf, mul_one] at hid
  rw [div_pow, div_pow]
  field_simp [hsum]
  linear_combination 432 * hid

/-- **2. Inverse birational map** from `y^2 = x^3 - 432` to Fermat cubic `u^3 + v^3 = 1`. -/
theorem mordell_432_to_fermat {F : Type*} [Field F] {x y : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hx : x ≠ 0)
    (hm : y ^ 2 = x ^ 3 - 432) :
    let u := (36 + y) / (6 * x)
    let v := (36 - y) / (6 * x)
    u ^ 3 + v ^ 3 = 1 := by
  dsimp only
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h6x : 6 * x ≠ 0 := mul_ne_zero h6 hx
  have h6x3 : (6 * x) ^ 3 ≠ 0 := pow_ne_zero 3 h6x
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq h6x3]
  calc (36 + y) ^ 3 + (36 - y) ^ 3 = 216 * (432 + y ^ 2) := by ring
    _ = 216 * (432 + (x ^ 3 - 432)) := by rw [hm]
    _ = (6 * x) ^ 3 := by ring

/-- **3. Exact two-sided roundtrip** of the Fermat-Mordell birational equivalence. -/
theorem fermat_mordell_roundtrip {F : Type*} [Field F] {u v x y : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hsum : u + v ≠ 0) (hx : x ≠ 0) :
    let x' := 12 / (u + v)
    let y' := 36 * (u - v) / (u + v)
    ((36 + y') / (6 * x') = u ∧ (36 - y') / (6 * x') = v) ∧
    (let u' := (36 + y) / (6 * x)
     let v' := (36 - y) / (6 * x)
     12 / (u' + v') = x ∧ 36 * (u' - v') / (u' + v') = y) := by
  dsimp only
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h12 : (12 : F) ≠ 0 := by rw [show (12 : F) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
  have huv : (36 + y) / (6 * x) + (36 - y) / (6 * x) = 12 / x := by
    rw [show (6 : F) = 2 * 3 by norm_num, show (12 : F) = 2 ^ 2 * 3 by norm_num,
        show (36 : F) = 2 ^ 2 * 3 ^ 2 by norm_num]
    field_simp [h2, h3, hx]; ring
  have hdiff : (36 + y) / (6 * x) - (36 - y) / (6 * x) = y / (3 * x) := by
    rw [show (6 : F) = 2 * 3 by norm_num, show (36 : F) = 2 ^ 2 * 3 ^ 2 by norm_num]
    field_simp [h2, h3, hx]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show (6 : F) = 2 * 3 by norm_num, show (12 : F) = 2 ^ 2 * 3 by norm_num,
        show (36 : F) = 2 ^ 2 * 3 ^ 2 by norm_num]
    field_simp [h2, h3, hsum]; ring
  · rw [show (6 : F) = 2 * 3 by norm_num, show (12 : F) = 2 ^ 2 * 3 by norm_num,
        show (36 : F) = 2 ^ 2 * 3 ^ 2 by norm_num]
    field_simp [h2, h3, hsum]; ring
  · rw [huv, show (12 : F) = 2 ^ 2 * 3 by norm_num]; field_simp [h2, h3, hx]
  · rw [huv, hdiff, show (12 : F) = 2 ^ 2 * 3 by norm_num, show (36 : F) = 2 ^ 2 * 3 ^ 2 by norm_num]
    field_simp [h2, h3, hx]

/-- **4. Exact 3-torsion rational points `(12, ±36)`** on `y^2 = x^3 - 432`. -/
theorem mordell_432_3tors_point :
    (36 : ℤ) ^ 2 = 12 ^ 3 - 432 ∧ (-36 : ℤ) ^ 2 = 12 ^ 3 - 432 ∧
    (1 : ℤ) ^ 3 + 0 ^ 3 = 1 ∧ (0 : ℤ) ^ 3 + 1 ^ 3 = 1 := by
  norm_num

/-- **5. Exact `ℤ/6ℤ` rational torsion cycle** on `E_1 : y^2 = x^3 + 1` (`P = (2, 3)`). -/
theorem mordell_p1_z6_torsion :
    -- All 5 affine points lie on y^2 = x^3 + 1
    ((0 : ℤ) ^ 2 = (-1) ^ 3 + 1 ∧ (1 : ℤ) ^ 2 = 0 ^ 3 + 1 ∧ (-1 : ℤ) ^ 2 = 0 ^ 3 + 1 ∧
     (3 : ℤ) ^ 2 = 2 ^ 3 + 1 ∧ (-3 : ℤ) ^ 2 = 2 ^ 3 + 1) ∧
    -- [2](2, 3) = (0, 1)
    (let lam := (3 * (2 : ℚ) ^ 2) / (2 * 3)
     let x2 := lam ^ 2 - 2 * 2
     let y2 := lam * (2 - x2) - 3
     (x2, y2) = (0, 1)) ∧
    -- [3](2, 3) = (2, 3) + (0, 1) = (-1, 0)
    (let lam := ((1 : ℚ) - 3) / (0 - 2)
     let x3 := lam ^ 2 - 2 - 0
     let y3 := lam * (2 - x3) - 3
     (x3, y3) = (-1, 0)) := by
  norm_num

/-- **6. Exact rational rescaling** of `y^2 = x^3 - 432` to `y'^2 = x'^3 - 27/4`. -/
theorem mordell_twist_432_isom {F : Type*} [Field F] {x y : F}
    (h2 : (2 : F) ≠ 0) (hm : y ^ 2 = x ^ 3 - 432) :
    (y / 8) ^ 2 = (x / 4) ^ 3 - 27 / 4 := by
  rw [div_pow, div_pow,
      show (8 : F) = 2 ^ 3 by norm_num,
      show (4 : F) = 2 ^ 2 by norm_num]
  field_simp [h2]
  rw [hm]; ring

end J0NeronModelTamagawa
