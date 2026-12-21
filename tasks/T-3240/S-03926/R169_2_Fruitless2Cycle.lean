import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R169.2: Fruitless 2-Cycle Characterization in Negation-Map Pollard-Rho
In any `AddCommGroup G`, if `R + M = -R`, then `(R + R) + M = 0`.
-/

theorem pollard_fruitless_2cycle {G : Type*} [AddCommGroup G] (R M : G)
    (hcyc : R + M = -R) :
    (R + R) + M = 0 := by
  calc (R + R) + M = R + (R + M) := by abel
    _ = R + (-R) := by rw [hcyc]
    _ = 0 := by abel
