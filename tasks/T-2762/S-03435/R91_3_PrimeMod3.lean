import Mathlib

namespace R91_3_PrimeMod3

/-- Every prime `p > 3` satisfies `p % 3 = 1 ∨ p % 3 = 2`, cleanly partitioning
all `j = 0` prime fields into ordinary (`p ≡ 1 mod 3`) and supersingular (`p ≡ 2 mod 3`). -/
theorem prime_gt_three_mod_three (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hndvd : ¬ (3 ∣ p) := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpeq
    · omega
    · omega
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- Mutual exclusivity of the ordinary and supersingular residue classes mod 3. -/
theorem mod_three_classes_disjoint (p : ℕ) : ¬ (p % 3 = 1 ∧ p % 3 = 2) := by
  omega

end R91_3_PrimeMod3
