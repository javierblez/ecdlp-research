import Mathlib.Tactic

/-!
# Bond Duration/Convexity, Vasicek, CIR Feller Condition, Ito, and Heston

Formalizes exact algebraic identities in fixed-income pricing and stochastic
calculus: second-order bond duration-convexity Taylor bound, Vasicek OU
mean-reversion fixed point, Cox-Ingersoll-Ross (CIR) Feller boundary condition,
Ito's lemma discrete quadratic variation term, and Heston stochastic variance.
-/

/-- Bond price duration-convexity Taylor approximation:
    for positive convexity `C > 0` and yield shift `Δy`,
    `-D * Δy ≤ -D * Δy + (C / 2) * Δy^2` (convexity ALWAYS improves bond return
    relative to the linear duration approximation for BOTH up and down rate moves!). -/
theorem bond_duration_convexity_bonus {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D C dy : K) (hC : 0 ≤ C) :
    -D * dy ≤ -D * dy + C / 2 * dy ^ 2 := by
  nlinarith [sq_nonneg dy]

/-- Vasicek short-rate mean-reversion step:
    `r_next = r + κ * (θ - r) * dt` (`0 < κ * dt < 1`) is a strict convex
    combination of current rate `r` and long-run mean `θ`, contracting `|r - θ|`! -/
theorem vasicek_mean_reversion_contraction {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (r θ κ dt : K)
    (h0 : 0 < κ * dt) (h1 : κ * dt < 1) :
    let rn := r + κ * (θ - r) * dt
    rn - θ = (1 - κ * dt) * (r - θ) ∧
    |rn - θ| ≤ |r - θ| := by
  intro rn
  have heq : rn - θ = (1 - κ * dt) * (r - θ) := by simp only [rn]; ring
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (r - θ)]

/-- Cox-Ingersoll-Ross (CIR) and Heston Feller boundary condition `2 * κ * θ ≥ σ^2`:
    ensures drift-to-diffusion boundary ratio `2 * κ * θ / σ^2 ≥ 1` (preventing
    the variance process from hitting zero!), and Heston long-run variance mean `θ`. -/
theorem cir_heston_feller_condition {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (κ θ σ : K) (hσ : 0 < σ) (hfeller : σ ^ 2 ≤ 2 * κ * θ) :
    1 ≤ 2 * κ * θ / σ ^ 2 ∧ 0 ≤ 2 * κ * θ - σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hσ)
  exact ⟨(one_le_div hσ2).mpr hfeller, by linarith⟩

/-- Discrete Ito lemma quadratic-variation correction for `f(x) = x^2` and
    `g(x) = x^3`:
    `f(x + dx) - f(x) = 2 * x * dx + (dx)^2` and
    `g(x + dx) - g(x) = 3 * x^2 * dx + 3 * x * (dx)^2 + (dx)^3`! -/
theorem ito_discrete_taylor_correction {R : Type} [CommRing R] (x dx : R) :
    (x + dx) ^ 2 - x ^ 2 = 2 * x * dx + dx ^ 2 ∧
    (x + dx) ^ 3 - x ^ 3 = 3 * x ^ 2 * dx + 3 * x * dx ^ 2 + dx ^ 3 := by
  exact ⟨by ring, by ring⟩

/-- Single-period Macaulay duration exact weighted-average formula for a 2-cashflow
    coupon bond with weights `w1, w2 ≥ 0`, `w1 + w2 = 1`: `t1 ≤ D ≤ t2` whenever `t1 ≤ t2`. -/
theorem macaulay_duration_convex_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w1 w2 t1 t2 : K)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1) (ht : t1 ≤ t2) :
    t1 ≤ w1 * t1 + w2 * t2 ∧ w1 * t1 + w2 * t2 ≤ t2 := by
  constructor
  · calc t1 = (w1 + w2) * t1 := by rw [hsum, one_mul]
      _ = w1 * t1 + w2 * t1 := add_mul w1 w2 t1
      _ ≤ w1 * t1 + w2 * t2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hw2)
  · calc w1 * t1 + w2 * t2
        ≤ w1 * t2 + w2 * t2 := add_le_add (mul_le_mul_of_nonneg_left ht hw1) le_rfl
      _ = (w1 + w2) * t2 := (add_mul w1 w2 t2).symm
      _ = t2 := by rw [hsum, one_mul]
