import Mathlib.Tactic

/-!
# Hamilton-Jacobi-Bellman, Continuous CARE, Lyapunov Stability, and Gronwall

Formalizes exact algebraic theorems in continuous-time optimal control and
differential equations: the scalar continuous algebraic Riccati equation (CARE)
and closed-loop Hurwitz stability, `2x2` triangular continuous Lyapunov balance,
stationary HJB quadratic optimality, and discrete Gronwall induction.
-/

/-- Continuous algebraic Riccati equation (CARE) for the scalar LQR system
    `x' = a * x + b * u` with cost `q * x^2 + r * u^2` (`b ≠ 0, q > 0, r > 0`):
    if `p > 0` solves `2 * a * p + q - b^2 * p^2 / r = 0`, then the optimal
    feedback gain `k = b * p / r` yields strictly Hurwitz closed-loop drift
    `a - b * k < 0`! -/
theorem continuous_care_scalar_hurwitz {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b q r p : K)
    (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hp : 0 < p)
    (hcare : 2 * a * p + q - b ^ 2 * p ^ 2 / r = 0) :
    let k := b * p / r
    a - b * k = -(q + b ^ 2 * p ^ 2 / r) / (2 * p) ∧
    a - b * k < 0 := by
  intro k
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have heq : a - b * k = -(q + b ^ 2 * p ^ 2 / r) / (2 * p) := by
    have ha : 2 * a * p = b ^ 2 * p ^ 2 / r - q := by linarith
    simp only [k]
    field_simp [hr0, hp0] at ha ⊢
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have hterm : 0 < b ^ 2 * p ^ 2 / r := div_pos (mul_pos hb2 (sq_pos_of_ne_zero hp0)) hr
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Stationary HJB quadratic Hamiltonian completion:
    `q * x^2 + r * u^2 + (2 * p * x) * (a * x + b * u)` (`r > 0`) equals
    `r * (u + (b * p / r) * x)^2 + (2 * a * p + q - b^2 * p^2 / r) * x^2`,
    so it vanishes at `u* = -(b * p / r) * x` iff the CARE holds. -/
theorem hjb_quadratic_hamiltonian_completion {K : Type} [Field K] [CharZero K]
    (a b q r p x u : K) (hr : r ≠ 0) :
    q * x ^ 2 + r * u ^ 2 + (2 * p * x) * (a * x + b * u) =
      r * (u + b * p / r * x) ^ 2 + (2 * a * p + q - b ^ 2 * p ^ 2 / r) * x ^ 2 := by
  field_simp [hr]
  ring

/-- Continuous Lyapunov equation `A^T P + P A = -Q` for the upper-triangular Hurwitz
    matrix `A = [[-a, c], [0, -b]]` (`a, b > 0`): exact solution entries for
    `Q = I` and strict positive-definiteness (`P_00 > 0`, `det(P) > 0`). -/
theorem lyapunov_continuous_2x2_hurwitz {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) (ha : 0 < a) (hb : 0 < b) :
    let p00 := 1 / (2 * a)
    let p01 := c / (2 * a * (a + b))
    let p11 := (1 + c ^ 2 / (a * (a + b))) / (2 * b)
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![-a, c], ![0, -b]]
    let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![p00, p01], ![p01, p11]]
    A.transpose * P + P * A = -(1 : Matrix (Fin 2) (Fin 2) K) ∧
    0 < p00 ∧
    0 < P.det := by
  intro p00 p01 p11 A P
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab : 0 < a + b := by linarith
  have hab0 : a + b ≠ 0 := ne_of_gt hab
  refine ⟨?_, div_pos one_pos (by linarith), ?_⟩
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [A, P, p00, p01, p11, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.neg_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       field_simp [ha0, hb0, hab0]; ring)
  · rw [Matrix.det_fin_two]
    simp only [P, p00, p01, p11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue]
    have hdet : 1 / (2 * a) * ((1 + c ^ 2 / (a * (a + b))) / (2 * b)) -
        c / (2 * a * (a + b)) * (c / (2 * a * (a + b))) =
        ((a + b) ^ 2 + c ^ 2) / (4 * a * b * (a + b) ^ 2) := by
      field_simp [ha0, hb0, hab0]
      ring
    rw [hdet]
    exact div_pos (by nlinarith [sq_nonneg c]) (by positivity)

/-- Viscosity comparison quadratic penalization:
    if `u x - v x ≤ u x0 - v x0` and `ε > 0`, adding `-ε * (x - x0)^2` yields
    a STRICT global maximum at `x0` for all `x ≠ x0`. -/
theorem viscosity_strict_maximum_penalization {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (ux vx ux0 vx0 x x0 ε : K)
    (hmax : ux - vx ≤ ux0 - vx0) (hε : 0 < ε) (hne : x ≠ x0) :
    ux - vx - ε * (x - x0) ^ 2 < ux0 - vx0 := by
  have hsq : 0 < (x - x0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpen : 0 < ε * (x - x0) ^ 2 := mul_pos hε hsq
  linarith

/-- Discrete Gronwall inequality by induction:
    if `α ≥ 0` and `u (k + 1) ≤ (1 + α) * u k + β` for every `k`, then
    `u k ≤ (1 + α)^k * u 0 + β * ∑_{i < k} (1 + α)^i`, together with the exact
    geometric sum identity `α * ∑_{i < k} (1 + α)^i = (1 + α)^k - 1`. -/
theorem gronwall_discrete_induction {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (u : ℕ → K) (α β : K)
    (hα : 0 ≤ α) (hstep : ∀ k : ℕ, u (k + 1) ≤ (1 + α) * u k + β) (k : ℕ) :
    u k ≤ (1 + α) ^ k * u 0 + β * ∑ i ∈ Finset.range k, (1 + α) ^ i ∧
    α * ∑ i ∈ Finset.range k, (1 + α) ^ i = (1 + α) ^ k - 1 := by
  constructor
  · induction k with
    | zero => simp
    | succ r ih =>
      have hs := hstep r
      have h1α : 0 ≤ 1 + α := by linarith
      have hmul : (1 + α) * u r ≤
          (1 + α) * ((1 + α) ^ r * u 0 + β * ∑ i ∈ Finset.range r, (1 + α) ^ i) :=
        mul_le_mul_of_nonneg_left ih h1α
      have hsum_eq : ∀ m : ℕ, (1 + α) * (∑ i ∈ Finset.range m, (1 + α) ^ i) + 1 =
          ∑ i ∈ Finset.range (m + 1), (1 + α) ^ i := by
        intro m
        induction m with
        | zero => simp
        | succ t iht =>
          calc (1 + α) * (∑ i ∈ Finset.range (t + 1), (1 + α) ^ i) + 1
              = (1 + α) * ((∑ i ∈ Finset.range t, (1 + α) ^ i) + (1 + α) ^ t) + 1 := by
                rw [Finset.sum_range_succ]
            _ = ((1 + α) * (∑ i ∈ Finset.range t, (1 + α) ^ i) + 1) + (1 + α) ^ (t + 1) := by
                rw [pow_succ']; ring
            _ = (∑ i ∈ Finset.range (t + 1), (1 + α) ^ i) + (1 + α) ^ (t + 1) := by rw [iht]
            _ = ∑ i ∈ Finset.range (t + 2), (1 + α) ^ i := by
                rw [Finset.sum_range_succ (n := t + 1), Finset.sum_range_succ (n := t)]
      calc u (r + 1)
          ≤ (1 + α) * u r + β := hs
        _ ≤ (1 + α) * ((1 + α) ^ r * u 0 + β * ∑ i ∈ Finset.range r, (1 + α) ^ i) + β := by
            linarith [hmul]
        _ = (1 + α) ^ (r + 1) * u 0 + β * ((1 + α) * (∑ i ∈ Finset.range r, (1 + α) ^ i) + 1) := by
            rw [pow_succ']; ring
        _ = (1 + α) ^ (r + 1) * u 0 + β * ∑ i ∈ Finset.range (r + 1), (1 + α) ^ i := by
            rw [hsum_eq r]
  · induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
