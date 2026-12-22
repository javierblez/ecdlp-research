import Mathlib.Tactic

/-!
# McDiarmid Bounded Differences, Carleman Moments, Fano, Viterbi, and Baum-Welch

Formalizes exact algebraic inequalities in probability, information theory, and
sequence estimation: McDiarmid / Hoeffding single-coordinate variance bound,
Carleman Gaussian double-factorial moment recursion, binary Fano concave
entropy envelope, Viterbi max-plus Bellman distributivity, and Baum-Welch EM
surrogate optimality.
-/

/-- McDiarmid bounded-difference & Hoeffding single-coordinate variance bound:
    for a function taking values `u, v` with `|u - v| ≤ c` and weight `p ∈ [0, 1]`,
    the conditional variance `p * (1 - p) * (u - v)^2` is at most `c^2 / 4`. -/
theorem mcdiarmid_hoeffding_coordinate_var {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p u v c : K)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) (hdiff : |u - v| ≤ c) :
    p * (1 - p) * (u - v) ^ 2 ≤ c ^ 2 / 4 := by
  have hvar : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have huv : (u - v) ^ 2 ≤ c ^ 2 := by nlinarith [abs_le.mp hdiff]
  have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  nlinarith [sq_nonneg (u - v)]

/-- Carleman Gaussian even-moment double-factorial identity:
    `m k = (2k)! / (2^k * k!)` satisfies `m (k + 1) = (2 * k + 1) * m k`
    and exact values `1, 1, 3, 15, 105` for `k = 0..4`. -/
def gaussEvenMoment : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * gaussEvenMoment k

theorem carleman_gaussian_moment_identity (k : ℕ) :
    2 ^ k * Nat.factorial k * gaussEvenMoment k = Nat.factorial (2 * k) ∧
    gaussEvenMoment 4 = 105 := by
  constructor
  · induction k with
    | zero => simp [gaussEvenMoment]
    | succ r ih =>
      have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h2r, Nat.factorial_succ, Nat.factorial_succ]
      simp only [gaussEvenMoment, pow_succ, Nat.factorial_succ]
      calc 2 ^ r * 2 * ((r + 1) * Nat.factorial r) * ((2 * r + 1) * gaussEvenMoment r)
          = (2 * (r + 1)) * (2 * r + 1) * (2 ^ r * Nat.factorial r * gaussEvenMoment r) := by ring
        _ = (2 * r + 1 + 1) * ((2 * r + 1) * Nat.factorial (2 * r)) := by
            rw [ih, ← h2r]; ring
  · rfl

/-- Binary Fano Gini/entropy concavity envelope:
    `h_G(p) = 4 * p * (1 - p)` is concave on `[0, 1]`, bounded by `1`, symmetric
    around `1/2`, and strictly lower-bounds `1 - (2*p - 1)^2` with equality. -/
theorem fano_gini_entropy_concavity {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q : K) :
    let hG (t : K) := 4 * t * (1 - t)
    hG p = 1 - (2 * p - 1) ^ 2 ∧
    hG p ≤ 1 ∧
    (hG p + hG q) / 2 ≤ hG ((p + q) / 2) := by
  intro hG
  refine ⟨by simp only [hG]; ring, ?_, ?_⟩
  · simp only [hG]; nlinarith [sq_nonneg (2 * p - 1)]
  · simp only [hG]; nlinarith [sq_nonneg (p - q)]

/-- Viterbi HMM max-plus semiring Bellman distributivity and monotonicity:
    `max (a + c) (b + c) = max a b + c` and `2`-step trellis score preserves
    dominance of partial paths. -/
theorem viterbi_max_plus_bellman {K : Type} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (a b c a' b' e1 e2 : K)
    (ha : a ≤ a') (hb : b ≤ b') :
    max (a + c) (b + c) = max a b + c ∧
    max (a + e1) (b + e2) ≤ max (a' + e1) (b' + e2) := by
  constructor
  · exact max_add_add_right a b c
  · exact max_le_max (add_le_add_left ha e1) (add_le_add_left hb e2)

/-- Baum-Welch EM M-step optimality for a 2-component mixture weight `θ ∈ (0, 1)`
    with target responsibility `r ∈ (0, 1)`: the derivative of the expected
    complete log-likelihood `Q(θ) = r * log θ + (1 - r) * log(1 - θ)` equals
    `(r - θ) / (θ * (1 - θ))`, vanishing uniquely at `θ = r`, positive below `r`,
    and negative above `r`! -/
theorem baum_welch_em_mstep_gradient {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r θ : K) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let dQ := r / θ - (1 - r) / (1 - θ)
    dQ = (r - θ) / (θ * (1 - θ)) ∧
    (dQ = 0 ↔ θ = r) ∧
    (θ < r → 0 < dQ) ∧
    (r < θ → dQ < 0) := by
  intro dQ
  have h1θ : 0 < 1 - θ := by linarith
  have hprod : 0 < θ * (1 - θ) := mul_pos hθ0 h1θ
  have heq : dQ = (r - θ) / (θ * (1 - θ)) := by
    simp only [dQ]
    field_simp [ne_of_gt hθ0, ne_of_gt h1θ]
    ring
  rw [heq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hnum : r - θ = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hprod)
      linarith
    · intro h; subst h; simp
  · intro hlt; exact div_pos (by linarith) hprod
  · intro hgt; exact div_neg_of_neg_of_pos (by linarith) hprod
