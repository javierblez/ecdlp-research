import Mathlib

/-- If `(m * p) • G0 = 0`, the projected generator `m • G0` is annihilated by `p`. -/
theorem pohlig_subgroup_order_p {G : Type*} [AddCommGroup G] (G0 : G) (m p : ℕ)
    (h : (m * p) • G0 = 0) : p • (m • G0) = 0 := by
  have hsmul : ∀ n : ℕ, n • (m • G0) = (n * m) • G0 := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [succ_nsmul, ih, Nat.succ_mul, add_nsmul]
  rw [hsmul p, Nat.mul_comm p m, h]
