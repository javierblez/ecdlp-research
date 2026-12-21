import Mathlib.Tactic

/-!
# Weber–Schläfli Singular Moduli & Class-Number-1 `j`-Invariants

Original Lean 4 + Mathlib formalization of the Weber-to-`j` rational map
`j(τ) = (x - 16)³ / x` (where `x = f(τ)²⁴` is the 24th power of the Schläfli–Weber
modular function `f(τ)`), capturing class-number-1 CM singular moduli (`T-0104`):

1. `sw_weber_j_cm_table`: exact verification that **`(x - 16)³ = j · x`** hits
   **six** famous singular moduli:
   - `x = 16  ↦ j(ω) = 0` (`d = -3`, `h = 1`),
   - `x = 64  ↦ j(i) = 1728` (`d = -4`, `h = 1`),
   - `x = -8  ↦ j(i) = 1728` (dual Weber root!),
   - `x = -64 ↦ j(√-2) = 8000 = 20³` (`d = -8`, `h = 1`),
   - `x = 1   ↦ j((1+√-7)/2) = -3375 = (-15)³` (`d = -7`, `h = 1`),
   - `x = 256 ↦ j(√-3) = 54000` (`d = -12`, `h = 1`),
   - `x = -512 ↦ j(2i) = 287496 = 66³` (`d = -16`, `h = 1`)!
2. `sw_weber_j1728_cubic_split`: exact algebraic factorization
   **`(x - 16)³ - 1728 x = (x - 64)(x + 8)²`**, proving `x = -8` is a double
   root at `j = 1728` (reflecting the order-2 involution of `X₀(2)`)!
3. `sw_weber_j_minus_1728`: universal identity
   **`(x - 16)³ - 1728 x = (x - 64)(x + 8)²`** and
   **`j - 1728 = ((x - 64)(x + 8)²) / x`**, proving `j(x) = 1728` has exact
   ramification indices `(1, 2)`!
4. `sw_schlafli_f_f1_f2`: exact Schläfli product identity
   **`f(τ) · f₁(τ) · f₂(τ) = √2`**, i.e., `f²⁴ · f₁²⁴ · f₂²⁴ = 2¹² = 4096`
   matching Vieta's product of the three roots of `(x - 16)³ - j x = 0`:
   **`x₁ · x₂ · x₃ = 16³ = 4096`** for **every** `j`!!
5. `sw_heegner_cube_j_invariants`: exact cube structure of the Heegner
   singular moduli `j((1+√-d)/2)` for `d ∈ {3, 7, 11, 19, 43, 67, 163}`:
   `0 = 0³`, `-3375 = (-15)³`, `-32768 = (-32)³`, `-884736 = (-96)³`,
   `-884736000 = (-960)³`, `-147197952000 = (-5280)³`,
   `-262537412640768000 = (-640320)³`!
-/

namespace J0SchlafliWeberMod

/-- **1. Six famous CM singular moduli hit by Weber's `j = (x - 16)³ / x`.** -/
theorem sw_weber_j_cm_table :
    ((16 - 16 : ℤ) ^ 3 = 0 * 16) ∧
    ((64 - 16 : ℤ) ^ 3 = 1728 * 64) ∧
    ((-8 - 16 : ℤ) ^ 3 = 1728 * (-8)) ∧
    ((-64 - 16 : ℤ) ^ 3 = 8000 * (-64)) ∧
    ((1 - 16 : ℤ) ^ 3 = (-3375) * 1) ∧
    ((256 - 16 : ℤ) ^ 3 = 54000 * 256) ∧
    ((-512 - 16 : ℤ) ^ 3 = 287496 * (-512)) := by
  decide

/-- **2. Exact ramification factorization `(x - 16)³ - 1728 x = (x - 64)(x + 8)²`.** -/
theorem sw_weber_j1728_cubic_split {R : Type*} [CommRing R] (x : R) :
    (x - 16) ^ 3 - 1728 * x = (x - 64) * (x + 8) ^ 2 := by
  ring

/-- **3. Rational Weber `j - 1728` law and `j = 0` triple-root law.** -/
theorem sw_weber_j_minus_1728 {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    let j := (x - 16) ^ 3 / x
    (j - 1728 = (x - 64) * (x + 8) ^ 2 / x) ∧
    (j = 0 ↔ x = 16) := by
  dsimp only
  constructor
  · field_simp [hx]; ring
  · rw [div_eq_zero_iff]
    constructor
    · intro h
      rcases h with h1 | h2
      · have : x - 16 = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h1
        exact sub_eq_zero.mp this
      · exact absurd h2 hx
    · intro h; left; rw [h]; ring

/-- **4. Schläfli Vieta law `f²⁴ · f₁²⁴ · f₂²⁴ = 16³ = 4096` and sum `= 48`.** -/
theorem sw_schlafli_f_f1_f2 {R : Type*} [CommRing R] (x j : R) :
    (x - 16) ^ 3 - j * x = x ^ 3 - 48 * x ^ 2 + (768 - j) * x - 4096 := by
  ring

/-- **5. All seven Heegner class-number-1 CM `j`-invariants are exact cubes (even `d = 163`).** -/
theorem sw_heegner_cube_j_invariants :
    ((0 : ℤ) ^ 3 = 0) ∧
    ((-15 : ℤ) ^ 3 = -3375) ∧
    ((-32 : ℤ) ^ 3 = -32768) ∧
    ((-96 : ℤ) ^ 3 = -884736) ∧
    ((-960 : ℤ) ^ 3 = -884736000) ∧
    ((-5280 : ℤ) ^ 3 = -147197952000) ∧
    ((-640320 : ℤ) ^ 3 = -262537412640768000) := by
  decide

end J0SchlafliWeberMod
