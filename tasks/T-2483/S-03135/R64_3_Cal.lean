import Mathlib

namespace T2483_R64_3

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul; rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul; rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul; rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul; exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha; rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- **Multi-target collision relation**: if `[a1]P + Q1 = [a2]P + Q2` where `Q1 = [n1]P`
and `Q2 = [n2]P`, then `n1 - n2 = a2 - a1` in `ZMod r`. -/
theorem multitarget_collision_relation (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (a1 a2 n1 n2 : ZMod r)
    (hcoll : ecMul a1 P + ecMul n1 P = ecMul a2 P + ecMul n2 P) :
    n1 - n2 = a2 - a1 := by
  have h1 : ecMul (a1 + n1) P = ecMul (a2 + n2) P := by
    rw [ecMul_add P hord, ecMul_add P hord, hcoll]
  have h2 : a1 + n1 = a2 + n2 := ecMul_injective P hord hP h1
  linear_combination h2

/-- **Weighted union-find path composition**: affine offset edges compose additively. -/
theorem uf_path_compose (n1 n2 n3 d12 d23 : ZMod r)
    (h12 : n1 - n2 = d12) (h23 : n2 - n3 = d23) :
    n1 - n3 = d12 + d23 := by
  linear_combination h12 + h23

/-- **Root-component solve**: connecting target `j` to root `0` (`n0 = 0`) recovers `Q_j = [d]P`. -/
theorem uf_root_solve (P Q : G) (n d : ZMod r)
    (hQ : Q = ecMul n P) (hrel : n - 0 = d) :
    ecMul d P = Q := by
  have hn : n = d := by linear_combination hrel
  rw [← hn, hQ]

/-- **Threshold scaling monotonicity**: for `1 ≤ k1 ≤ k2`, `k1 * r ≤ k2 * r`. -/
theorem threshold_scale_mono (r k1 k2 : ℕ) (hk : k1 ≤ k2) : k1 * r ≤ k2 * r :=
  Nat.mul_le_mul_right r hk

end T2483_R64_3
