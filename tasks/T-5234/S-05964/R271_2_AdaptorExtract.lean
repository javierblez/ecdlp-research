import Mathlib.Tactic

namespace ECDLP.R271

/-- Secret adaptor witness extraction from a completed signature `s = s_hat + t`:
    `s - s_hat = t` and `(s - s_hat) • P = T`. -/
theorem adaptor_secret_extract {G : Type*} [AddCommGroup G]
    (P T : G) (s s_hat t : ℤ)
    (hT : T = t • P)
    (hs : s = s_hat + t) :
    (s - s_hat = t) ∧ ((s - s_hat) • P = T) := by
  have ht : s - s_hat = t := by omega
  exact ⟨ht, by rw [ht, hT]⟩

end ECDLP.R271
