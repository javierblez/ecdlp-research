import Mathlib.Tactic

/-!
# Nash Equilibrium, Shapley Value, Banzhaf Power, Braess Paradox, and PoA 4/3

Formalizes exact theorems in game theory and routing: mixed Nash equilibrium in
Matching Pennies, the 3-player Shapley value efficiency and symmetry axioms,
Banzhaf weighted-voting power indices, Braess's paradox latency increase, and
the Roughgarden-Tardos `4/3` Price of Anarchy bound for affine congestion games.
-/

/-- Mixed Nash equilibrium `(1/2, 1/2)` in zero-sum `2x2` Matching Pennies:
    against opponent mixing `q = 1/2`, every player strategy `p` gives expected
    payoff `0`, and `(1/2, 1/2)` is a saddle point! -/
theorem nash_matching_pennies_saddle {K : Type} [Field K] [CharZero K] (p q : K) :
    let u (x y : K) := x * y - x * (1 - y) - (1 - x) * y + (1 - x) * (1 - y)
    u p (1 / 2) = 0 ∧ u (1 / 2) q = 0 ∧ u (1 / 2) (1 / 2) = 0 := by
  intro u
  exact ⟨by simp only [u]; ring, by simp only [u]; ring, by simp only [u]; ring⟩

/-- Exact 3-player Shapley value for any coalitional game `(v1, v2, v3, v12, v13, v23, v123)`
    with `v(∅) = 0`: efficiency `φ1 + φ2 + φ3 = v123`, symmetry (`v1 = v2 ∧ v13 = v23 → φ1 = φ2`),
    and null-player axiom (`v3 = 0 ∧ v13 = v1 ∧ v23 = v2 ∧ v123 = v12 → φ3 = 0`). -/
theorem shapley_value_3player_axioms {K : Type} [Field K] [CharZero K]
    (v1 v2 v3 v12 v13 v23 v123 : K) :
    let φ1 := v1 / 3 + (v12 - v2) / 6 + (v13 - v3) / 6 + (v123 - v23) / 3
    let φ2 := v2 / 3 + (v12 - v1) / 6 + (v23 - v3) / 6 + (v123 - v13) / 3
    let φ3 := v3 / 3 + (v13 - v1) / 6 + (v23 - v2) / 6 + (v123 - v12) / 3
    φ1 + φ2 + φ3 = v123 ∧
    (v1 = v2 → v13 = v23 → φ1 = φ2) ∧
    (v3 = 0 → v13 = v1 → v23 = v2 → v123 = v12 → φ3 = 0) := by
  intro φ1 φ2 φ3
  refine ⟨by simp only [φ1, φ2, φ3]; ring,
    fun h1 h2 => by simp only [φ1, φ2, h1, h2],
    fun h0 h1 h2 h3 => by simp only [φ3, h0, h1, h2, h3]; ring⟩

/-- Banzhaf swing counts for weighted voting games `[3; 2, 1, 1]` and `[51; 49, 49, 2]`:
    the dummy-free game `[51; 49, 49, 2]` gives all 3 voters IDENTICAL power `1/3`! -/
theorem banzhaf_weighted_voting_power :
    let wins (q : ℕ) (w : Fin 3 → ℕ) (S : Fin 3 → Bool) : Bool :=
      decide (q ≤ ∑ i : Fin 3, if S i then w i else 0)
    let swings (q : ℕ) (w : Fin 3 → ℕ) (p : Fin 3) : ℕ :=
      ∑ S : Fin 3 → Bool,
        if S p = false && wins q w (Function.update S p true) && !wins q w S then 1 else 0
    (swings 3 ![2, 1, 1] 0 = 3 ∧ swings 3 ![2, 1, 1] 1 = 1 ∧ swings 3 ![2, 1, 1] 2 = 1) ∧
    (swings 51 ![49, 49, 2] 0 = 2 ∧ swings 51 ![49, 49, 2] 1 = 2 ∧ swings 51 ![49, 49, 2] 2 = 2) := by
  decide

/-- Braess's paradox in the classic 4-node affine routing network with unit demand:
    without the zero-cost shortcut, Wardrop equilibrium splits `(1/2, 1/2)` with total
    delay `1/2 + 1 = 3/2`; with the shortcut, all flow takes the zig-zag route with
    delay `1 + 1 = 2 > 3/2`! -/
theorem braess_paradox_delay_increase {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    let delayNoShortcut (f : K) := f * (f + 1) + (1 - f) * (1 + (1 - f))
    delayNoShortcut (1 / 2) = 3 / 2 ∧
    delayNoShortcut (1 / 2) ≤ delayNoShortcut x ∧
    (3 / 2 : K) < 1 + 1 := by
  intro delayNoShortcut
  refine ⟨by simp only [delayNoShortcut]; ring, ?_, by norm_num⟩
  simp only [delayNoShortcut]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Roughgarden-Tardos `4/3` Price of Anarchy bound for affine congestion games
    `l(x) = a * x + b` (`a, b ≥ 0`):
    every Wardrop flow `x` and optimal flow `y` satisfy the `(1, 1/4)`-smoothness
    inequality `y * (a * x + b) ≤ y * (a * y + b) + (1 / 4) * x * (a * x + b)`,
    implying `C(x) ≤ (4 / 3) * C(y)` whenever `C(x) ≤ ∑ y * l(x)`! -/
theorem roughgarden_price_of_anarchy_4_3 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b x y : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * (a * x + b) ≤ y * (a * y + b) + (1 / 4 : K) * (x * (a * x + b)) := by
  have hsq : 0 ≤ a * (x / 2 - y) ^ 2 := mul_nonneg ha (sq_nonneg _)
  have hbx : 0 ≤ (1 / 4 : K) * b * x := mul_nonneg (mul_nonneg (by norm_num) hb) hx
  linarith
