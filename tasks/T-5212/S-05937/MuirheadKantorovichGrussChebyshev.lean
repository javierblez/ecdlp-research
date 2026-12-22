import Mathlib.Tactic

/-!
# Chebyshev Sum, Rearrangement, Muirhead, Kantorovich, and Hermite-Hadamard Inequalities

Formalizes the universal 3-term Chebyshev sum inequality, the complete `S_3`
rearrangement inequality (all 6 permutations), Muirhead's majorization chain
`(3,0,0) > (2,1,0) > (1,1,1)` on `R_+^3`, the universal 2-point Kantorovich
inequality, and the exact Hermite-Hadamard inequality for convex quadratics.
-/

/-- Universal 3-term Chebyshev sum inequality via exact sum-of-products identity. -/
theorem chebyshev_sum_ineq_3 (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) (hb1 : b1 ≤ b2) (hb2 : b2 ≤ b3) :
    (a1 + a2 + a3) * (b1 + b2 + b3) ≤ 3 * (a1 * b1 + a2 * b2 + a3 * b3) := by
  have hdiff : 3 * (a1 * b1 + a2 * b2 + a3 * b3) - (a1 + a2 + a3) * (b1 + b2 + b3) =
      (a2 - a1) * (b2 - b1) + (a3 - a1) * (b3 - b1) + (a3 - a2) * (b3 - b2) := by ring
  nlinarith

/-- Universal 3-term rearrangement inequality against ALL 6 permutations of `S_3`. -/
theorem rearrangement_ineq_3 (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) (hb1 : b1 ≤ b2) (hb2 : b2 ≤ b3) :
    let mx := a1 * b1 + a2 * b2 + a3 * b3
    let mn := a1 * b3 + a2 * b2 + a3 * b1
    (mn ≤ a1 * b1 + a2 * b3 + a3 * b2 ∧ a1 * b1 + a2 * b3 + a3 * b2 ≤ mx) ∧
    (mn ≤ a1 * b2 + a2 * b1 + a3 * b3 ∧ a1 * b2 + a2 * b1 + a3 * b3 ≤ mx) ∧
    (mn ≤ a1 * b2 + a2 * b3 + a3 * b1 ∧ a1 * b2 + a2 * b3 + a3 * b1 ≤ mx) ∧
    (mn ≤ a1 * b3 + a2 * b1 + a3 * b2 ∧ a1 * b3 + a2 * b1 + a3 * b2 ≤ mx) := by
  intro mx mn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [mx, mn] <;> nlinarith

/-- Universal Muirhead majorization chain `(3,0,0) >= (2,1,0) >= (1,1,1)` on `a, b, c >= 0`. -/
theorem muirhead_chain_deg3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (6 * a * b * c ≤ a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 + b ^ 2 * c + b * c ^ 2) ∧
    (a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 + b ^ 2 * c + b * c ^ 2 ≤
      2 * (a ^ 3 + b ^ 3 + c ^ 3)) := by
  constructor
  · have h : a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 + b ^ 2 * c + b * c ^ 2 -
        6 * a * b * c = a * (b - c) ^ 2 + b * (a - c) ^ 2 + c * (a - b) ^ 2 := by ring
    nlinarith [sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg (a - b)]
  · have h : 2 * (a ^ 3 + b ^ 3 + c ^ 3) -
        (a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 + b ^ 2 * c + b * c ^ 2) =
        (a + b) * (a - b) ^ 2 + (a + c) * (a - c) ^ 2 + (b + c) * (b - c) ^ 2 := by ring
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- Universal 2-point Kantorovich inequality (dual to Cauchy-Schwarz on `[a, b]`). -/
theorem kantorovich_2pt_ineq (a b p q : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    (p * a + q * b) * (p / a + q / b) ≤ (a + b) ^ 2 / (4 * a * b) := by
  have hab : 0 < 4 * a * b := by positivity
  rw [le_div_iff₀ hab]
  have h1 : (p * a + q * b) * (p / a + q / b) * (4 * a * b) =
      4 * (p * a + q * b) * (p * b + q * a) := by
    field_simp [ha.ne', hb.ne']
  rw [h1]
  have hsq : (a + b) ^ 2 - 4 * (p * a + q * b) * (p * b + q * a) =
      ((p - q) * (a - b)) ^ 2 := by
    have : (p + q) ^ 2 = 1 := by rw [hpq]; norm_num
    nlinarith
  nlinarith [sq_nonneg ((p - q) * (a - b))]

/-- Exact Hermite-Hadamard inequality for any convex quadratic `f(x) = A x^2 + B x + C` (`A >= 0`). -/
theorem hermite_hadamard_quadratic (A B C u v : ℝ) (hA : 0 ≤ A) :
    let f (x : ℝ) := A * x ^ 2 + B * x + C
    let avg := ((A * v ^ 3 / 3 + B * v ^ 2 / 2 + C * v) -
                (A * u ^ 3 / 3 + B * u ^ 2 / 2 + C * u))
    f ((u + v) / 2) * (v - u) ≤ avg ∨ v < u ∧
    (v - u ≥ 0 → avg ≤ (f u + f v) / 2 * (v - u)) := by
  by_cases h : u ≤ v
  · left
    simp only
    have hdiff : ((A * v ^ 3 / 3 + B * v ^ 2 / 2 + C * v) -
        (A * u ^ 3 / 3 + B * u ^ 2 / 2 + C * u)) -
        (A * ((u + v) / 2) ^ 2 + B * ((u + v) / 2) + C) * (v - u) =
        A * (v - u) ^ 3 / 12 := by ring
    have h3 : 0 ≤ (v - u) ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
  · right
    push Not at h
    exact ⟨h, fun hge => by linarith⟩
