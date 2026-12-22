import Mathlib

namespace ECDLP
namespace R323

theorem H2 (K : Type*) [Field K] (lam d0 d1 d2 : K) (j : Nat)
    (h : ¬ (4 * lam * (1 - lam) = 0))
    (hrec : 4 * lam * (1 - lam) * d2 + 4 * ((j : K) + 1) * (1 - 2 * lam) * d1 - (2 * (j : K) + 1) ^ 2 * d0 = 0)
    (h0 : d0 = 0) (h1 : d1 = 0) : d2 = 0 := by
  rw [h0, h1] at hrec
  have hz : 4 * lam * (1 - lam) * d2 = 0 := by
    linear_combination hrec
  exact (mul_eq_zero.mp hz).resolve_left h

end R323
end ECDLP
