import Mathlib.Tactic

/-!
# Metropolis-Hastings, Gibbs Sampler, Langevin OU, and Fokker-Planck Master Eq

Formalizes exact detailed balance of the Metropolis-Hastings acceptance rule,
stationarity of the general finite 2-variable Gibbs sampler, Euler-Maruyama
Langevin Ornstein-Uhlenbeck stationary variance and contraction, the discrete
Fokker-Planck current-balance equation, and 2-state MCMC spectral-gap mixing.
-/

/-- Exact Metropolis-Hastings detailed balance for ALL strictly positive target
    weights `πx, πy > 0` and proposal densities `qxy, qyx > 0`:
    `πx * qxy * min(1, (πy * qyx) / (πx * qxy)) = πy * qyx * min(1, (πx * qxy) / (πy * qyx))`. -/
theorem metropolis_hastings_detailed_balance {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (πx πy qxy qyx : K)
    (hπx : 0 < πx) (hπy : 0 < πy) (hqxy : 0 < qxy) (hqyx : 0 < qyx) :
    let a := πx * qxy
    let b := πy * qyx
    a * min 1 (b / a) = b * min 1 (a / b) := by
  intro a b
  have ha : 0 < a := mul_pos hπx hqxy
  have hb : 0 < b := mul_pos hπy hqyx
  have h1 : a * min 1 (b / a) = min a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, min_eq_left ((one_le_div ha).mpr hab), mul_one]
    · rw [min_eq_right hba, min_eq_right ((div_le_one ha).mpr hba), mul_div_cancel₀ _ (ne_of_gt ha)]
  have h2 : b * min 1 (a / b) = min b a := by
    rcases le_total b a with hba | hab
    · rw [min_eq_left hba, min_eq_left ((one_le_div hb).mpr hba), mul_one]
    · rw [min_eq_right hab, min_eq_right ((div_le_one hb).mpr hab), mul_div_cancel₀ _ (ne_of_gt hb)]
  rw [h1, h2, min_comm]

/-- Exact stationarity of the finite 2-variable Gibbs sampler updating `x` given `y`:
    `∑_x π(x, y) * (π(x', y) / ∑_u π(u, y)) = π(x', y)` whenever `∑_u π(u, y) ≠ 0`. -/
theorem gibbs_sampler_conditional_stationary {α β : Type*} [Fintype α]
    (π : α → β → ℚ) (x' : α) (y : β)
    (hZ : ∑ u : α, π u y ≠ 0) :
    ∑ x : α, π x y * (π x' y / ∑ u : α, π u y) = π x' y := by
  rw [← Finset.sum_mul, mul_div_assoc', mul_div_cancel_left₀ _ hZ]

/-- Discrete Euler-Maruyama Langevin / Ornstein-Uhlenbeck variance evolution:
    `v_next = (1 - γ * h)^2 * v + 2 * γ * h * σ^2` (for `0 < γ * h < 2`) has unique
    fixed point `v* = σ^2 / (1 - γ * h / 2)` and contracts toward `v*` by factor `(1 - γ * h)^2 < 1`. -/
theorem langevin_ou_stationary_variance {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (γ h σ v : K)
    (h0 : 0 < γ * h) (h2 : γ * h < 2) :
    let vStar := σ ^ 2 / (1 - γ * h / 2)
    let vNext := (1 - γ * h) ^ 2 * v + 2 * γ * h * σ ^ 2
    vNext - vStar = (1 - γ * h) ^ 2 * (v - vStar) ∧
    (1 - γ * h) ^ 2 < 1 := by
  intro vStar vNext
  have hden : 1 - γ * h / 2 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [vNext, vStar]
    field_simp [hden]
    ring
  · nlinarith

/-- Discrete 1D Fokker-Planck / birth-death master equation:
    defining probability current `J k = p k * r k - p (k + 1) * l (k + 1)`,
    detailed balance `J k = 0` for all `k` gives zero net flux `J k - J (k + 1) = 0`,
    and total flux telescopes across any finite window `∑_{k < n} (J k - J (k + 1)) = J 0 - J n`. -/
theorem fokker_planck_discrete_master_eq {R : Type} [CommRing R]
    (p r l : ℕ → R) (n : ℕ) :
    let J (k : ℕ) := p k * r k - p (k + 1) * l (k + 1)
    ((∀ k, p k * r k = p (k + 1) * l (k + 1)) → ∀ k, J k - J (k + 1) = 0) ∧
    (∑ k ∈ Finset.range n, (J k - J (k + 1))) = J 0 - J n := by
  intro J
  refine ⟨?_, ?_⟩
  · intro hdb k
    simp only [J, hdb k, hdb (k + 1), sub_self]
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Reversible 2-state MCMC spectral gap and variance contraction:
    for transition matrix `P = [[1 - a, a], [b, 1 - b]]` with `0 < a + b < 2`,
    the non-trivial eigenvalue is `lam2 = 1 - (a + b)` with `|lam2| < 1` and
    eigen-relation `P.mulVec ![a, -b] = lam2 • ![a, -b]`. -/
theorem mcmc_two_state_spectral_gap {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (hab0 : 0 < a + b) (hab2 : a + b < 2) :
    let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1 - a, a], ![b, 1 - b]]
    let lam2 := 1 - (a + b)
    P.mulVec ![a, -b] = lam2 • ![a, -b] ∧
    |lam2| < 1 := by
  intro P lam2
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [P, lam2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [abs_lt]; constructor <;> linarith
