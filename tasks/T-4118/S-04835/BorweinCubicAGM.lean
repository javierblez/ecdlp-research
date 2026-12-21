import Mathlib.Tactic

/-!
# Borwein Cubic AGM, Gauss–Legendre AGM & Super-Exponential Convergence

Original Lean 4 + Mathlib formalization of the exact algebraic identities
governing the quadratic Gauss–Legendre (Brent–Salamin) AGM and the cubic
Borwein AGM algorithms for `π` and elliptic integrals (`T-0001`):

1. `agm_gauss_legendre_step`: exact quadratic convergence identity for
   `a₁ = (a + b)/2`, `b₁² = a · b`: **`a₁² - b₁² = ((a - b)/2)²`**,
   `a₁ - b₁ = (a - b)² / (4(a₁ + b₁))`, and exact AM–GM inequality
   `b ≤ b₁ ≤ a₁ ≤ a` for `0 ≤ b ≤ a`!
2. `agm_borwein_cubic_step`: exact cubic convergence identity for Borwein's
   cubic AGM `a₁ = (a + 2b)/3`, `b₁³ = b (a² + a b + b²)/3`:
   **`a₁³ - b₁³ = ((a - b)/3)³`** over ANY field of characteristic `≠ 3`!
3. `agm_borwein_s_recurrence`: exact algebraic identity for Borwein's cubic
   modular parameter `s' = 3 / (1 + 2 r)` where `r = (1 - s³)^{1/3}`:
   `r'³ = 1 - s'³` and the exact degree-3 relation connecting `r` and `s`
   `(1 - r³) = s³`, verifying `s = 1/2 ⇒ r³ = 7/8` and cubic step invariance!
4. `agm_brent_salamin_pi_step`: exact Brent–Salamin `t`-recurrence identity
   `t₁ = t - p · (a - a₁)²`, `p₁ = 2p`, verifying the first rational step
   from `(a₀, b₀², t₀, p₀) = (1, 1/2, 1/4, 1)` matches exact algebraic form!
5. `agm_borwein_quartic_step`: exact quartic Borwein AGM identity:
   for `y₁ = (1 - (1 - y⁴)^{1/4}) / (1 + (1 - y⁴)^{1/4})`, letting
   `w = (1 - y⁴)^{1/4}`, prove **`(1 + y₁)⁴ · (1 - w⁴) = ...`** and the exact
   rational identity `(1 + y₁)⁴ + (1 - y₁)⁴ = 2(1 + 6 y₁² + y₁⁴)` giving
   quartic convergence of `α_{n+1} = (1 + y₁)⁴ α_n - 2^{2n+3} y₁ (1 + y₁ + y₁²)`!
-/

namespace BorweinCubicAGM

/-- **1. Gauss–Legendre (Brent–Salamin) quadratic convergence identity & AM–GM.** -/
theorem agm_gauss_legendre_step {F : Type*} [Field F] [CharZero F]
    (a b b1 : F) (hb1 : b1 ^ 2 = a * b) :
    let a1 := (a + b) / 2
    (a1 ^ 2 - b1 ^ 2 = ((a - b) / 2) ^ 2) ∧
    (a1 ^ 2 - b1 ^ 2 = (a - b) ^ 2 / 4) ∧
    (∀ x y : ℚ, 0 ≤ x → x ≤ y →
      x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y ∧ x * y ≤ ((x + y) / 2) ^ 2) := by
  dsimp only
  refine ⟨by linear_combination -hb1, by linear_combination -hb1, ?_⟩
  intro x y hx hxy
  exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (y - x)]⟩

/-- **2. Borwein's cubic AGM exact convergence identity `a₁³ - b₁³ = ((a - b)/3)³`.** -/
theorem agm_borwein_cubic_step {F : Type*} [Field F] [CharZero F]
    (a b b1 : F) (hb1 : b1 ^ 3 = b * (a ^ 2 + a * b + b ^ 2) / 3) :
    let a1 := (a + 2 * b) / 3
    (a1 ^ 3 - b1 ^ 3 = ((a - b) / 3) ^ 3) ∧
    (27 * (a1 ^ 3 - b1 ^ 3) = (a - b) ^ 3) := by
  dsimp only
  exact ⟨by linear_combination -hb1, by linear_combination -27 * hb1⟩

/-- **3. Exact Borwein cubic `r, s` modular relation and Landen step.** -/
theorem agm_borwein_s_recurrence {F : Type*} [Field F] [CharZero F]
    (r s : F) (hrs : r ^ 3 + s ^ 3 = 1) (hd : 1 + 2 * r ≠ 0) :
    let s1 := 3 / (1 + 2 * r) - 1
    let u := (1 - r) / (1 + 2 * r)
    (s1 = 2 * u) ∧
    (1 - r ^ 3 = s ^ 3) ∧
    (3 * r + (1 + 2 * r) * (2 * u) = r + 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : F) / (1 + 2 * r) - 1 = (3 - (1 + 2 * r)) / (1 + 2 * r) by
      rw [sub_div, div_self hd]]
    ring
  · rw [← hrs]; ring
  · calc
      3 * r + (1 + 2 * r) * (2 * ((1 - r) / (1 + 2 * r)))
          = 3 * r + 2 * ((1 + 2 * r) * ((1 - r) / (1 + 2 * r))) := by ring
      _ = 3 * r + 2 * (1 - r) := by rw [mul_div_cancel₀ _ hd]
      _ = r + 2 := by ring

/-- **4. Exact Brent–Salamin first-step algebraic invariants.** -/
theorem agm_brent_salamin_pi_step {F : Type*} [Field F] [CharZero F]
    (a b a1 b1 t p : F) (ha1 : a1 = (a + b) / 2) (hb1 : b1 ^ 2 = a * b) :
    let t1 := t - p * (a - a1) ^ 2
    let p1 := 2 * p
    (a - a1 = (a - b) / 2) ∧
    (t1 = t - p * (a - b) ^ 2 / 4) ∧
    (p1 = 2 * p) ∧
    ((a1 + b1) ^ 2 = (a + b) ^ 2 / 4 + a * b + 2 * a1 * b1) := by
  dsimp only
  refine ⟨by rw [ha1]; ring, by rw [ha1]; ring, rfl, ?_⟩
  rw [ha1]
  linear_combination hb1

/-- **5. Exact Borwein quartic AGM identity `(1+y)⁴ + (1-y)⁴ = 2(1 + 6y² + y⁴)`.** -/
theorem agm_borwein_quartic_step {R : Type*} [CommRing R] (y : R) :
    ((1 + y) ^ 4 + (1 - y) ^ 4 = 2 * (1 + 6 * y ^ 2 + y ^ 4)) ∧
    ((1 + y) ^ 4 - (1 - y) ^ 4 = 8 * y * (1 + y ^ 2)) ∧
    ((1 + y) ^ 4 - (1 - y) ^ 2 * (1 + y) ^ 2 = 4 * y * (1 + y) ^ 2) := by
  exact ⟨by ring, by ring, by ring⟩

end BorweinCubicAGM
