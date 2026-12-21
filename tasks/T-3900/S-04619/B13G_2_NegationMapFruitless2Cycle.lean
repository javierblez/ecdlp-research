import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B13G_2

/-- Wiener-Zuccherato (1998) exact characterization of double-negation fruitless 2-cycles in
    Pollard-rho negation-map `r`-adding walks: two negated steps `X ↦ -(X + M1) ↦ -(-(X + M1) + M2)`
    trap back at `X` IF AND ONLY IF both steps chose the exact same jump `M1 = M2`. -/
theorem negation_double_2cycle_iff {G : Type*} [AddCommGroup G] (X M1 M2 : G) :
    -(-(X + M1) + M2) = X ↔ M1 = M2 := by
  have hsimp : -(-(X + M1) + M2) = X + (M1 - M2) := by abel
  rw [hsimp]
  constructor
  · intro h
    have h0 : M1 - M2 = 0 := by
      have := congrArg (· - X) h
      calc M1 - M2 = (X + (M1 - M2)) - X := by abel
        _ = X - X := this
        _ = 0 := sub_self X
    exact sub_eq_zero.mp h0
  · intro h
    rw [h, sub_self, add_zero]

/-- Single-negation 2-cycle criterion and lookahead escape guarantee:
    (1) `-(X + M1) + M2 = X ↔ (2 : ℤ) • X + M1 = M2`, and
    (2) switching the second jump to any `M3 ≠ M1` strictly escapes the double-negation 2-cycle. -/
theorem negation_single_2cycle_and_escape {G : Type*} [AddCommGroup G] (X M1 M2 M3 : G) :
    ((-(X + M1)) + M2 = X ↔ (2 : ℤ) • X + M1 = M2) ∧
    (M1 ≠ M3 → -(-(X + M1) + M3) ≠ X) := by
  constructor
  · constructor
    · intro h
      have := congrArg (· + (X + M1)) h
      calc (2 : ℤ) • X + M1 = X + (X + M1) := by rw [two_zsmul]; abel
        _ = (-(X + M1) + M2) + (X + M1) := this.symm
        _ = M2 := by abel
    · intro h
      rw [← h, two_zsmul]
      abel
  · intro hne hcyc
    exact hne ((negation_double_2cycle_iff X M1 M3).mp hcyc)

end B13G_2
