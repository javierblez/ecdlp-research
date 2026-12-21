import Mathlib

namespace R119_1_PHProjection

/-- Exact Pohlig-Hellman subgroup projection in any `AddCommGroup`:
if `Q = x • P`, `N • P = 0`, and `q ∣ N`, then `(N / q) • Q = (x % q) • ((N / q) • P)`. -/
theorem pohlig_hellman_subgroup_projection {G : Type*} [AddCommGroup G]
    (P Q : G) (N q x : ℕ)
    (hQ : Q = x • P) (hord : N • P = 0) (hdvd : q ∣ N) :
    (N / q) • Q = (x % q) • ((N / q) • P) := by
  have h1 : (N / q) * x = (x / q) * N + (x % q) * (N / q) := by
    have hdiv : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
    have hNq : (N / q) * q = N := Nat.div_mul_cancel hdvd
    calc (N / q) * x = (N / q) * (q * (x / q) + x % q) := congrArg ((N / q) * ·) hdiv
      _ = ((N / q) * q) * (x / q) + (N / q) * (x % q) := by ring
      _ = (x / q) * N + (x % q) * (N / q) := by rw [hNq]; ring
  rw [hQ, smul_smul, h1, add_nsmul, ← smul_smul, hord, smul_zero, zero_add, smul_smul]

end R119_1_PHProjection
