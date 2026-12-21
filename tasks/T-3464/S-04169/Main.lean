import Mathlib

theorem mov_dlog_reduction
    {G T : Type*} [AddCommGroup G] [Group T]
    (e : G → G → T)
    (h_add_left : ∀ U V W : G, e (U + V) W = e U W * e V W)
    (_h_add_right : ∀ U V W : G, e U (V + W) = e U V * e U W)
    (P R : G) (x : ℕ) (Q_target : G)
    (hQ : Q_target = x • P) :
    e Q_target R = (e P R) ^ x := by
  subst hQ
  induction x with
  | zero =>
      have h0 : e 0 R = e 0 R * e 0 R := by simpa using h_add_left 0 0 R
      have h0' : e 0 R * e 0 R = e 0 R * 1 := by
        rw [mul_one, ← h0]
      have hone : e 0 R = 1 := mul_left_cancel h0'
      simp [hone]
  | succ x ih =>
      have hsucc : (Nat.succ x) • P = x • P + P := by
        rw [Nat.succ_eq_add_one, add_smul, one_smul]
      rw [hsucc, h_add_left, ih, pow_succ]
