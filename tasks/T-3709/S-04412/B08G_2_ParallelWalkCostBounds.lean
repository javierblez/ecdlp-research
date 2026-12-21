import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B08G_2

/-- Exact multiplication savings of Montgomery batch inversion across `n` parallel Pollard-rho
    affine walks: `n*(I + M_add) - (I + 3*(n - 1) + n*M_add) = (n - 1)*(I - 3)`, strictly
    positive for every `n ≥ 2` whenever field inversion costs `I > 3` multiplications. -/
theorem batch_inv_exact_savings (n I M_add : ℤ) (hn : 2 ≤ n) (hI : 3 < I) :
    n * (I + M_add) - (I + 3 * (n - 1) + n * M_add) = (n - 1) * (I - 3) ∧
    0 < n * (I + M_add) - (I + 3 * (n - 1) + n * M_add) := by
  have hid : n * (I + M_add) - (I + 3 * (n - 1) + n * M_add) = (n - 1) * (I - 3) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith

/-- Exact break-even threshold where batched affine addition (`I + 3*(n-1) + 3*n` multiplications
    for `n` walks) strictly beats Jacobian mixed addition (`11*n` multiplications):
    holds if and only if `I < 5*n + 3`. -/
theorem batched_affine_beats_jacobian_iff (n I : ℤ) :
    I + 3 * (n - 1) + 3 * n < 11 * n ↔ I < 5 * n + 3 := by
  constructor <;> intro h <;> linarith

end B08G_2
