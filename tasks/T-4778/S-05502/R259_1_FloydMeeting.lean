import Mathlib.Tactic

namespace ECDLP.R259

/-- Floyd's cycle-finding meeting theorem for an eventually periodic Pollard's rho walk:
    if `X (n + lam) = X n` for all `n >= mu`, then for every `k : Nat` and `m >= mu`,
    `X (m + k * lam) = X m`; in particular at `m = k * lam >= mu`, `X (2 * m) = X m`. -/
theorem floyd_cycle_meeting {α : Type*}
    (X : ℕ → α) (mu lam : ℕ)
    (hper : ∀ n, mu ≤ n → X (n + lam) = X n) :
    ∀ k m, mu ≤ m → X (m + k * lam) = X m := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp
  | succ k ih =>
    intro m hm
    have hstep : m + (k + 1) * lam = (m + k * lam) + lam := by ring
    rw [hstep, hper (m + k * lam) (by omega), ih m hm]

end ECDLP.R259
