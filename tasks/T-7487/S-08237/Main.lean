import Mathlib

namespace ECDLP.R326

/--
Subgroup projection for Pohlig–Hellman.

In any additive commutative group `G`, if `N • P = 0`, `Q = k • P`, and
`N = m * d`, then multiplying by `m` projects the discrete logarithm onto
the order-`d` subgroup:
`m • Q = (k % d) • (m • P)`.
-/
theorem H1 (G : Type*) [AddCommGroup G] (P Q : G) (N m d k : ℕ)
    (hN : N = m * d) (hP : N • P = 0) (hQ : Q = k • P) :
    m • Q = (k % d) • (m • P) := by
  have hk : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
  have hmk : m * k = N * (k / d) + (k % d) * m := by
    calc m * k = m * (d * (k / d) + k % d) := congrArg (fun t => m * t) hk
      _ = (m * d) * (k / d) + (k % d) * m := by ring
      _ = N * (k / d) + (k % d) * m := by rw [← hN]
  calc m • Q = m • (k • P) := by rw [hQ]
    _ = (m * k) • P := by rw [← mul_smul]
    _ = (N * (k / d) + (k % d) * m) • P := by rw [hmk]
    _ = (N * (k / d)) • P + ((k % d) * m) • P := by rw [add_nsmul]
    _ = (k / d) • (N • P) + ((k % d) * m) • P := by
          rw [Nat.mul_comm N (k / d), mul_smul]
    _ = (k / d) • (0 : G) + ((k % d) * m) • P := by rw [hP]
    _ = 0 + ((k % d) * m) • P := by rw [nsmul_zero]
    _ = ((k % d) * m) • P := by rw [zero_add]
    _ = (k % d) • (m • P) := by rw [mul_smul]

/-- Convenience restatement with `N = m * d` oriented as `m * d = N`. -/
theorem H1_contraction (G : Type*) [AddCommGroup G] (P Q : G) (N m d k : ℕ)
    (hN : m * d = N) (hP : N • P = 0) (hQ : Q = k • P) :
    m • Q = (k % d) • (m • P) :=
  H1 G P Q N m d k hN.symm hP hQ

end ECDLP.R326
