import Mathlib

namespace R97_2_VietaEigen

/-- Exact Vieta conjugate-eigenvalue relations for `φ^2 + φ + 1 = 0` over `ZMod r`:
`lam2 = -lam - 1` is also a root, with `lam + lam2 = -1` and `lam * lam2 = 1`. -/
theorem vieta_eigenvalue_pair (r : ℕ) (lam : ZMod r) (h : lam ^ 2 + lam + 1 = 0) :
    (-lam - 1) ^ 2 + (-lam - 1) + 1 = 0 ∧ lam + (-lam - 1) = -1 ∧ lam * (-lam - 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · linear_combination -h

/-- Exact square-conjugate identity: `lam^2 = -lam - 1` whenever `lam^2 + lam + 1 = 0`. -/
theorem eigenvalue_sq_eq_conj (r : ℕ) (lam : ZMod r) (h : lam ^ 2 + lam + 1 = 0) :
    lam ^ 2 = -lam - 1 := by
  linear_combination h

end R97_2_VietaEigen
