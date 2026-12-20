import Mathlib

namespace T2512_R53_3

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul; rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

/-- **OMDL kernel-line reconstruction**:
if `n_j = n0_j + s * d_j` in `ZMod r` and `Q_j = [n_j]P`, then
`[n0_j]P + [s]([d_j]P) = Q_j` for every target `j`, so recovering the single scalar `s`
on the 1D kernel line recovers all `q + 1` discrete logarithms simultaneously. -/
theorem omdl_kernel_reconstruction (P : G) (hord : r • P = 0) {m : ℕ}
    (Q : Fin m → G) (n0 d n : Fin m → ZMod r) (s : ZMod r)
    (hQ : ∀ j, Q j = ecMul (n j) P)
    (hline : ∀ j, n j = n0 j + s * d j) :
    ∀ j, ecMul (n0 j) P + ecMul s (ecMul (d j) P) = Q j := by
  intro j
  rw [← ecMul_mul P hord, ← ecMul_add P hord, ← hline j, ← hQ j]

/-- **Reduced 1D ECDLP target identity**:
for any index `j0` with `d j0 ≠ 0`, `Q j0 - [n0 j0]P = [s]([d j0]P)`. -/
theorem omdl_reduced_1d_target (P : G) (hord : r • P = 0) {m : ℕ}
    (Q : Fin m → G) (n0 d n : Fin m → ZMod r) (s : ZMod r)
    (hQ : ∀ j, Q j = ecMul (n j) P)
    (hline : ∀ j, n j = n0 j + s * d j) (j0 : Fin m) :
    Q j0 - ecMul (n0 j0) P = ecMul s (ecMul (d j0) P) := by
  have h := omdl_kernel_reconstruction P hord Q n0 d n s hQ hline j0
  rw [← h, add_sub_cancel_left]

end T2512_R53_3
