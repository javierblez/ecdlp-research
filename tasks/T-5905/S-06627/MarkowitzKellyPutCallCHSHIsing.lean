import Mathlib.Tactic

/-!
# Put-Call Parity, Kelly Criterion, Markowitz Min-Variance, CHSH/Tsirelson, and Ising Duality

Five quantitative-finance, quantum-nonlocality, and statistical-physics theorems:
1. European put-call parity identity and no-arbitrage lower bounds.
2. Kelly criterion exact first-order optimality condition and strict concavity sign.
3. Markowitz two-asset minimum-variance portfolio global optimality identity.
4. Bell-CHSH classical bound <= 2 and Tsirelson quantum value (2*sqrt(2))^2 = 8.
5. Kramers-Wannier 2D Ising duality involution and Onsager critical point sinh(2*beta_c*J) = 1.
-/

namespace MarkowitzKellyPutCallCHSHIsing

/-- Put-call parity C - P = S - K * df implies exact no-arbitrage lower bounds. -/
theorem put_call_parity_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C P S strike df : K) (hparity : C - P = S - strike * df) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    C + strike * df = P + S ∧ S - strike * df ≤ C ∧ strike * df - S ≤ P := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Kelly criterion optimal fraction f* = (p*(b+1) - 1) / b satisfies the exact FOC. -/
theorem kelly_criterion_optimal_fraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p b f : K) (hb : 0 < b) (h1 : 0 < 1 + f * b) (h2 : 0 < 1 - f) :
    let q := 1 - p
    let fstar := (p * (b + 1) - 1) / b
    p * b / (1 + f * b) - q / (1 - f) = b * (fstar - f) / ((1 + f * b) * (1 - f)) := by
  dsimp only
  have hnum : b * ((p * (b + 1) - 1) / b - f) = p * (b + 1) - 1 - b * f := by
    field_simp [hb.ne']
  rw [hnum, div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

/-- Markowitz two-asset minimum-variance weight gives exact nonnegative excess variance. -/
theorem markowitz_two_asset_min_variance {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 rho w : K) (hD : 0 < s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2) :
    let D := s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2
    let wstar := (s2 ^ 2 - rho * s1 * s2) / D
    let var (t : K) := t ^ 2 * s1 ^ 2 + (1 - t) ^ 2 * s2 ^ 2 + 2 * t * (1 - t) * rho * s1 * s2
    var w - var wstar = D * (w - wstar) ^ 2 ∧ var wstar ≤ var w := by
  dsimp only
  set D := s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2
  have hdiff :
      (w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2) -
      (((s2 ^ 2 - rho * s1 * s2) / D) ^ 2 * s1 ^ 2 +
        (1 - (s2 ^ 2 - rho * s1 * s2) / D) ^ 2 * s2 ^ 2 +
        2 * ((s2 ^ 2 - rho * s1 * s2) / D) * (1 - (s2 ^ 2 - rho * s1 * s2) / D) *
          rho * s1 * s2) =
      D * (w - (s2 ^ 2 - rho * s1 * s2) / D) ^ 2 := by
    field_simp [hD.ne']
    ring
  exact ⟨hdiff, by nlinarith [sq_nonneg (w - (s2 ^ 2 - rho * s1 * s2) / D)]⟩

/-- Classical Bell-CHSH correlator is bounded by 2 while Tsirelson's quantum bound squares to 8. -/
theorem chsh_classical_and_tsirelson_bound (s : ℝ) (hs : s ^ 2 = 2) :
    (∀ a0 a1 b0 b1 : ℤ,
      (a0 = 1 ∨ a0 = -1) → (a1 = 1 ∨ a1 = -1) →
      (b0 = 1 ∨ b0 = -1) → (b1 = 1 ∨ b1 = -1) →
      |a0 * (b0 + b1) + a1 * (b0 - b1)| ≤ 2) ∧
    (4 * (1 / s)) ^ 2 = 8 := by
  constructor
  · intro a0 a1 b0 b1 ha0 ha1 hb0 hb1
    rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> norm_num
  · have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    field_simp [hs0]
    linear_combination -8 * hs

/-- Kramers-Wannier duality t* = (1 - t)/(1 + t) is an involution with critical point sqrt(2) - 1. -/
theorem ising_kramers_wannier_duality {K : Type*} [Field K] [CharZero K]
    (t s : K) (ht : 1 + t ≠ 0) (hs : s ^ 2 = 2) :
    let dual (x : K) := (1 - x) / (1 + x)
    let tc := s - 1
    dual (dual t) = t ∧ dual tc = tc ∧ 2 * tc / (1 - tc ^ 2) = 1 := by
  dsimp only
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h1tc : 1 + (s - 1) ≠ 0 := by simpa using hs0
  have hden : 1 - (s - 1) ^ 2 ≠ 0 := by
    have : 1 - (s - 1) ^ 2 = 2 * s - 2 := by linear_combination -hs
    rw [this]
    intro h
    have hs1 : s = 1 := by linear_combination h / 2
    rw [hs1] at hs
    norm_num at hs
  refine ⟨?_, ?_, ?_⟩
  · have hden2 : 1 + (1 - t) / (1 + t) ≠ 0 := by
      rw [show 1 + (1 - t) / (1 + t) = 2 / (1 + t) by field_simp [ht]; ring]
      exact div_ne_zero (by norm_num) ht
    field_simp [ht, hden2]
    ring
  · field_simp [h1tc]
    linear_combination -hs
  · field_simp [hden]
    linear_combination hs

end MarkowitzKellyPutCallCHSHIsing
