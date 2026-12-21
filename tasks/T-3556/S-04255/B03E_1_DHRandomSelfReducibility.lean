import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B03E_1

/-- Exact additive random self-reducibility of ECDLP: shifting target `Q` by `r • P`
    bijectively shifts its discrete log by `+r`, equating worst-case and average-case hardness. -/
theorem ecdlp_additive_self_red {G : Type*} [AddCommGroup G]
    (P Q : G) (x r : ℤ) :
    Q = x • P ↔ Q + r • P = (x + r) • P := by
  rw [add_zsmul]
  constructor
  · intro h; rw [h]
  · intro h
    have hsub := congrArg (· - r • P) h
    have hl : Q + r • P - r • P = Q := by abel
    have hr : x • P + r • P - r • P = x • P := by abel
    rw [hl, hr] at hsub
    exact hsub

/-- Affine ECDLP rerandomization recovery: if `Q' = a • Q + b • P` and an oracle returns
    `x'` with `x' • P = Q'`, then `a • Q = (x' - b) • P`. -/
theorem ecdlp_affine_self_red {G : Type*} [AddCommGroup G]
    (P Q Q' : G) (a b x' : ℤ)
    (hQ' : Q' = a • Q + b • P)
    (horacle : x' • P = Q') :
    a • Q = (x' - b) • P := by
  rw [sub_zsmul]
  have h : a • Q + b • P = x' • P := hQ'.symm.trans horacle.symm
  have hsub := congrArg (· - b • P) h
  have hl : a • Q + b • P - b • P = a • Q := by abel
  have hr : x' • P - b • P = x' • P + -(b • P) := by abel
  rw [hl, hr] at hsub
  exact hsub

/-- Additive-homomorphic ElGamal decryption: adding two ciphertexts `(C1, D1)` and `(C2, D2)`
    encrypted under `Q = d • P` decrypts cleanly to `M1 + M2`. -/
theorem elgamal_homomorphic_decrypt {G : Type*} [AddCommGroup G]
    (P Q M1 M2 : G) (d r1 r2 : ℤ)
    (hQ : Q = d • P) :
    ((M1 + r1 • Q) + (M2 + r2 • Q)) - d • (r1 • P + r2 • P) = M1 + M2 := by
  rw [hQ, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have hc1 : d * r1 = r1 * d := Int.mul_comm d r1
  have hc2 : d * r2 = r2 * d := Int.mul_comm d r2
  rw [hc1, hc2]
  abel

end B03E_1
