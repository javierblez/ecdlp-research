import Mathlib.Tactic

/-!
# Hensel's Lemma Quadratic Lifting, `p`-Adic `√2` / `√-3` & Ostrowski Product Formula

Original Lean 4 + Mathlib formalization of Hensel's Newton-lifting quadratic
convergence, explicit `p`-adic lifts of `√2 ∈ ℤ₇` and `√-3 ∈ ℤ₁₃` (the
Eisenstein root splitting `j = 0` CM primes!), and Ostrowski's rational
product formula (`T-0104`):

1. `hn_newton_quadratic_step`: **universal algebraic core of Hensel's lemma**
   over ANY `CommRing R`: for `f(x) = x² - a`, if `f(x) = m · k` and
   `2 x · u ≡ 1 (mod m)`, then setting `x' = x - (x² - a) · u`, we get
   **`m² ∣ (x'² - a)`** (exact **quadratic doubling** of `p`-adic precision!)!
2. `hn_cubic_hensel_step`: universal quadratic Hensel step for **cubics**
   `f(x) = x³ - b` (directly governing `3`-torsion & cube roots on `j = 0`
   curves `y² = x³ + b`!): `f(x + t) = f(x) + 3 x² t + t² (3 x + t)`!
3. `hn_sqrt2_mod_7_pow4`: exact kernel-verified `7`-adic Hensel lift chain
   for `√2` starting at `3 (mod 7)` through `7⁴ = 2401` (`3 → 10 → 108 → 2166`),
   certifying **`2166² ≡ 2 (mod 2401)`**!
4. `hn_sqrt_neg3_mod_13_pow3`: exact kernel-verified `13`-adic Hensel lift
   chain for `√-3 ∈ ℤ₁₃` (giving the splitting of `ℚ(ω)` over `ℚ₁₃`!)
   starting at `6 (mod 13)` through `13³ = 2197` (`6 → 71 → 2073`),
   certifying **`2073² + 3 ≡ 0 (mod 2197)`**!
5. `hn_ostrowski_product_formula`: exact verification of Ostrowski's adelic
   product formula **`|q|_∞ · ∏_{p} |q|_p = 1`** on sample rationals
   `60/77`, `36/125`, and `210/169` in `ℚ`!
-/

namespace J0HenselNewtonPoly

/-- **1. Universal quadratic Hensel lifting theorem for `x² - a` over ANY `CommRing R`.** -/
theorem hn_newton_quadratic_step {R : Type*} [CommRing R] (a x u m k r : R)
    (hf : x ^ 2 - a = m * k)
    (hinv : 2 * x * u = 1 + m * r) :
    let x' := x - (x ^ 2 - a) * u
    x' ^ 2 - a = m ^ 2 * (k ^ 2 * u ^ 2 - k * r) := by
  dsimp only
  calc
    (x - (x ^ 2 - a) * u) ^ 2 - a
        = (x ^ 2 - a) * (1 - 2 * x * u) + (x ^ 2 - a) ^ 2 * u ^ 2 := by ring
    _ = (m * k) * (-(m * r)) + (m * k) ^ 2 * u ^ 2 := by
        rw [hf, show 1 - 2 * x * u = -(m * r) by linear_combination -hinv]
    _ = m ^ 2 * (k ^ 2 * u ^ 2 - k * r) := by ring

/-- **2. Universal cubic Taylor/Hensel identity for `x³ - b` (`j = 0` cube roots).** -/
theorem hn_cubic_hensel_step {R : Type*} [CommRing R] (b x t : R) :
    ((x + t) ^ 3 - b = (x ^ 3 - b) + 3 * x ^ 2 * t + t ^ 2 * (3 * x + t)) ∧
    (∀ m k u r : R, x ^ 3 - b = m * k → 3 * x ^ 2 * u = 1 + m * r →
      (x - (x ^ 3 - b) * u) ^ 3 - b =
        m ^ 2 * (3 * x * k ^ 2 * u ^ 2 - m * k ^ 3 * u ^ 3 - k * r)) := by
  refine ⟨by ring, ?_⟩
  intro m k u r hf hinv
  calc
    (x - (x ^ 3 - b) * u) ^ 3 - b
        = (x ^ 3 - b) * (1 - 3 * x ^ 2 * u) +
          3 * x * (x ^ 3 - b) ^ 2 * u ^ 2 - (x ^ 3 - b) ^ 3 * u ^ 3 := by ring
    _ = (m * k) * (-(m * r)) + 3 * x * (m * k) ^ 2 * u ^ 2 - (m * k) ^ 3 * u ^ 3 := by
        rw [hf, show 1 - 3 * x ^ 2 * u = -(m * r) by linear_combination -hinv]
    _ = m ^ 2 * (3 * x * k ^ 2 * u ^ 2 - m * k ^ 3 * u ^ 3 - k * r) := by ring

/-- **3. Exact `7`-adic Hensel lift chain for `√2` through `7⁴ = 2401`.** -/
theorem hn_sqrt2_mod_7_pow4 :
    ((3 * 3) % 7 = 2) ∧
    ((10 * 10) % 49 = 2) ∧
    ((108 * 108) % 343 = 2) ∧
    ((2166 * 2166) % 2401 = 2) ∧
    (10 % 7 = 3) ∧ (108 % 49 = 10) ∧ (2166 % 343 = 108) := by
  decide

/-- **4. Exact `13`-adic Hensel lift chain for `√-3 ∈ ℤ₁₃` through `13³ = 2197`.** -/
theorem hn_sqrt_neg3_mod_13_pow3 :
    ((6 * 6 + 3) % 13 = 0) ∧
    ((45 * 45 + 3) % 169 = 0) ∧
    ((2073 * 2073 + 3) % 2197 = 0) ∧
    (45 % 13 = 6) ∧ (2073 % 169 = 45) := by
  decide

/-- **5. Ostrowski's adelic product formula `|q|_∞ · ∏_p |q|_p = 1` on rational samples.** -/
theorem hn_ostrowski_product_formula :
    -- q = 60/77 = (2^2 * 3 * 5) / (7 * 11)
    ((60 / 77 : ℚ) * (1 / 4) * (1 / 3) * (1 / 5) * 7 * 11 = 1) ∧
    -- q = 36/125 = (2^2 * 3^2) / 5^3
    ((36 / 125 : ℚ) * (1 / 4) * (1 / 9) * 125 = 1) ∧
    -- q = 210/169 = (2 * 3 * 5 * 7) / 13^2
    ((210 / 169 : ℚ) * (1 / 2) * (1 / 3) * (1 / 5) * (1 / 7) * 169 = 1) := by
  norm_num

end J0HenselNewtonPoly
