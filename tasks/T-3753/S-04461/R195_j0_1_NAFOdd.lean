import Mathlib.Tactic.Linarith

namespace R195_j0_1

/-- Every odd integer k satisfies either k ≡ 1 (mod 4) or k ≡ -1 (mod 4),
    guaranteeing that subtracting d in {-1, +1} makes (k - d)/2 even (the NAF non-adjacency property). -/
theorem naf_odd_mod_four (k : ℤ) (hodd : k % 2 = 1) :
    (k - 1) % 4 = 0 ∨ (k + 1) % 4 = 0 := by
  omega

end R195_j0_1
