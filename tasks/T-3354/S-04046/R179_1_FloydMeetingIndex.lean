import Mathlib.Tactic.Linarith

/-!
# R179.1: Floyd Tortoise-Hare Cycle Meeting Index Identity
Proves over `ℕ` that whenever `mu ≤ t` and `t = q * lam`, the hare offset
`2 * t - mu` exceeds the tortoise offset `t - mu` by the exact cycle multiple
`q * lam`, guaranteeing tortoise-hare collision inside the rho cycle.
-/

theorem floyd_meeting_index (t mu q lam : ℕ) (hmu : mu ≤ t) (ht : t = q * lam) :
    (t - mu) + q * lam = 2 * t - mu := by
  omega
