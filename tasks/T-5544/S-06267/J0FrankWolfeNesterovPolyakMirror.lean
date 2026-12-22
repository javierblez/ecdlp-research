import Mathlib.Tactic

/-!
# Frank-Wolfe, Nesterov Acceleration, Polyak Step, and Mirror Descent

Formalizes exact algebraic identities and convergence bounds for first-order
optimization: the Frank-Wolfe duality-gap quadratic step identity, Nesterov's
momentum parameter lower bound `t_k >= (k + 1) / 2`, Polyak's exact step-size
Lyapunov contraction, and Euclidean mirror-descent 3-point descent inequality.
-/

/-- Frank-Wolfe exact step identity on `f(x) = x^2` over `[0, 1]`:
    for linear minimization oracle `s = 0`, duality gap `g(x) = 2 * x^2`, and
    convex combination `x' = (1 - γ) * x`,
    `f(x') = f(x) - γ * g(x) + γ^2 * f(x)`, and for `0 ≤ γ ≤ 1` we get
    `f(x') ≤ (1 - γ) * f(x)`. -/
theorem frank_wolfe_gap_and_step {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x γ : K) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let f (u : K) := u ^ 2
    let g (u : K) := 2 * u ^ 2
    f ((1 - γ) * x) = f x - γ * g x + γ ^ 2 * f x ∧
    f ((1 - γ) * x) ≤ (1 - γ) * f x := by
  intro f g
  refine ⟨by simp only [f, g]; ring, ?_⟩
  simp only [f]
  nlinarith [sq_nonneg x, mul_nonneg hγ0 (sub_nonneg.mpr hγ1)]

/-- Nesterov acceleration sequence growth bound:
    if `t 0 = 1`, `1 ≤ t k` for all `k`, and `(t (k + 1))^2 - t (k + 1) = (t k)^2`,
    then `t k ≥ (k + 1) / 2` for every `k : ℕ` (giving the `O(1 / (k + 1)^2)` rate). -/
theorem nesterov_growth_recurrence {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t : ℕ → K)
    (h0 : t 0 = 1) (hge : ∀ k, 1 ≤ t k)
    (hrec : ∀ k, (t (k + 1)) ^ 2 - t (k + 1) = (t k) ^ 2) :
    ∀ k : ℕ, ((k : K) + 1) / 2 ≤ t k := by
  intro k
  induction k with
  | zero => rw [h0]; norm_num
  | succ r ih =>
    by_contra hlt
    push_neg at hlt
    have hr_ge : (1 : K) ≤ t (r + 1) := hge (r + 1)
    have hrec_r := hrec r
    have hpos : (0 : K) ≤ ((r : K) + 1) / 2 := by positivity
    push_cast at hlt
    have hsq1 : (t (r + 1) - 1 / 2) ^ 2 < (((r : K) + 1) / 2) ^ 2 := by
      nlinarith
    have hsq2 : (((r : K) + 1) / 2) ^ 2 ≤ (t r) ^ 2 := by
      nlinarith
    nlinarith

/-- Polyak step-size Lyapunov contraction:
    for `x_next = x - α * g` with `α = Δ / g^2` (`g ≠ 0`),
    `(x_next - x*)^2 = (x - x*)^2 - (2 * Δ * (g * (x - x*)) - Δ^2) / g^2`;
    in particular whenever `Δ ≤ g * (x - x*)` (convexity lower bound `f(x) - f* ≤ g*(x - x*)`),
    we get the exact contraction `(x_next - x*)^2 ≤ (x - x*)^2 - Δ^2 / g^2`. -/
theorem polyak_step_lyapunov_contraction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x xs g Δ : K) (hg : g ≠ 0) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ g * (x - xs)) :
    let α := Δ / g ^ 2
    let xn := x - α * g
    (xn - xs) ^ 2 = (x - xs) ^ 2 - (2 * Δ * (g * (x - xs)) - Δ ^ 2) / g ^ 2 ∧
    (xn - xs) ^ 2 ≤ (x - xs) ^ 2 - Δ ^ 2 / g ^ 2 := by
  intro α xn
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  have heq : (xn - xs) ^ 2 = (x - xs) ^ 2 - (2 * Δ * (g * (x - xs)) - Δ ^ 2) / g ^ 2 := by
    simp only [xn, α]
    field_simp [hg]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum : Δ ^ 2 ≤ 2 * Δ * (g * (x - xs)) - Δ ^ 2 := by
    nlinarith [mul_nonneg hΔ0 (sub_nonneg.mpr hΔ)]
  linarith [div_le_div_of_nonneg_right hnum (le_of_lt hg2)]

/-- Mirror-descent Euclidean proximal 3-point identity and regret step:
    for `x_next = x - η * g`, exact distance evolution is
    `(u - x_next)^2 - (u - x)^2 = 2 * η * g * (u - x) + η^2 * g^2`,
    which rearranges to `g * (x - u) = ((u - x)^2 - (u - x_next)^2) / (2 * η) + η * g^2 / 2`. -/
theorem mirror_descent_step_identity {K : Type} [Field K] [CharZero K]
    (u x g η : K) (hη : η ≠ 0) :
    let xn := x - η * g
    (u - xn) ^ 2 - (u - x) ^ 2 = 2 * η * g * (u - x) + η ^ 2 * g ^ 2 ∧
    g * (x - u) = ((u - x) ^ 2 - (u - xn) ^ 2) / (2 * η) + η * g ^ 2 / 2 := by
  intro xn
  refine ⟨by simp only [xn]; ring, ?_⟩
  simp only [xn]
  field_simp [hη]
  ring

/-- Nesterov momentum extrapolation identity:
    with `y = x + β * (x - xp)` and step `x_next = y - η * g`,
    exact quadratic difference decomposes into kinetic plus gradient terms. -/
theorem nesterov_momentum_extrapolation {R : Type} [CommRing R]
    (x xp y g β η : R) (hy : y = x + β * (x - xp)) :
    let xn := y - η * g
    xn - x = β * (x - xp) - η * g ∧
    (xn - y) ^ 2 = η ^ 2 * g ^ 2 := by
  intro xn
  subst hy
  exact ⟨by simp only [xn]; ring, by simp only [xn]; ring⟩
