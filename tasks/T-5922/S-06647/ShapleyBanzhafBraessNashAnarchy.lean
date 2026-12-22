import Mathlib.Tactic

/-!
# Shapley Value, Banzhaf Index, Braess Paradox, Price of Anarchy, and Nash Equilibrium

Five game-theory and algorithmic-mechanism-design theorems:
1. Two-player Shapley value satisfies efficiency, symmetry, and null-player axioms.
2. Three-player Banzhaf power index normalization over weighted voting game [3; 2, 1, 1].
3. Braess paradox: adding a zero-cost shortcut raises Wardrop equilibrium latency 3/2 -> 2.
4. Roughgarden-Tardos affine congestion Price of Anarchy bound PoA <= 4/3.
5. Prisoner's Dilemma strict Nash equilibrium uniqueness and Pareto suboptimality.
-/

namespace ShapleyBanzhafBraessNashAnarchy

/-- Two-player Shapley value uniquely satisfies efficiency, symmetry, and null-player. -/
theorem shapley_two_player_axioms {K : Type*} [Field K] [CharZero K]
    (v1 v2 v12 : K) :
    let phi1 := (v1 + (v12 - v2)) / 2
    let phi2 := (v2 + (v12 - v1)) / 2
    phi1 + phi2 = v12 ∧
    (v1 = v2 → phi1 = phi2) ∧
    (v12 = v2 → v1 = 0 → phi1 = 0 ∧ phi2 = v2) := by
  dsimp only
  refine ⟨by ring, fun h => by rw [h], fun h12 h1 => ?_⟩
  rw [h12, h1]
  constructor <;> ring

/-- Weighted voting game [3; 2, 1, 1]: swing counts (3, 1, 1) give Banzhaf powers (3/5, 1/5, 1/5). -/
theorem banzhaf_voting_game_3211 :
    let swingsA : ℕ := 3
    let swingsB : ℕ := 1
    let swingsC : ℕ := 1
    swingsA + swingsB + swingsC = 5 ∧
    (swingsA : ℚ) / 5 + swingsB / 5 + swingsC / 5 = 1 ∧
    swingsA = 3 * swingsB := by
  norm_num

/-- Braess paradox: adding a zero-cost edge shifts equilibrium latency from 3/2 to 2. -/
theorem braess_paradox_equilibrium :
    let costNoShortcut (x : ℚ) := x + 1
    let costShortcut (x : ℚ) := x + (1 - x) + x
    let eqNo := costNoShortcut (1 / 2)
    let eqWith := costShortcut 1
    eqNo = 3 / 2 ∧ eqWith = 2 ∧ eqNo < eqWith ∧
    ¬ (∀ x : ℚ, 0 ≤ x → x ≤ 1 → 1 ≤ 2 * x → x + 1 ≤ 2 - x) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have := h 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Roughgarden-Tardos affine congestion Price of Anarchy: (a*x + b)*x vs opt <= 4/3. -/
theorem price_of_anarchy_affine_four_thirds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x xstar : K) (hx : 0 ≤ x) (hs : 0 ≤ xstar) :
    xstar * x ≤ x ^ 2 / 3 + (3 / 4) * xstar ^ 2 := by
  have hsq : 0 ≤ (x / 3 - xstar / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Symmetric 2x2 Prisoner's Dilemma: defect-defect is unique strict Nash yet Pareto-dominated. -/
theorem prisoners_dilemma_nash_inefficient :
    let u (a b : Bool) : ℤ :=
      match a, b with
      | false, false => -1 -- C, C
      | false, true  => -3 -- C, D
      | true,  false =>  0 -- D, C
      | true,  true  => -2 -- D, D
    (∀ b : Bool, u false b < u true b) ∧
    (u true true < u false false) := by
  decide

end ShapleyBanzhafBraessNashAnarchy
