import Mathlib

namespace T2501_R50_3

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

/-- **G_6-orbit multi-target collision recovery**:
if `[a1]P + [u1]([n1]P) = [a2]P + [u2]([n2]P)` with `u1 ≠ 0`, then
`n1 = (u2 / u1) * n2 + (a2 - a1) / u1` in `ZMod r`. -/
theorem g6_multitarget_collision_relation (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (a1 a2 u1 u2 n1 n2 : ZMod r) (hu1 : u1 ≠ 0)
    (hcoll : ecMul a1 P + ecMul u1 (ecMul n1 P) = ecMul a2 P + ecMul u2 (ecMul n2 P)) :
    n1 = (u2 / u1) * n2 + (a2 - a1) / u1 := by
  rw [← ecMul_mul P hord, ← ecMul_mul P hord, ← ecMul_add P hord, ← ecMul_add P hord] at hcoll
  have hlin : a1 + u1 * n1 = a2 + u2 * n2 := ecMul_injective P hord hP hcoll
  field_simp [hu1]
  linear_combination hlin

/-- **Affine-scaled union-find path compression**:
if `n1 = m1 * n2 + d1` and `n2 = m2 * n3 + d2`, then `n1 = (m1 * m2) * n3 + (m1 * d2 + d1)`. -/
theorem affine_uf_compress (n1 n2 n3 m1 d1 m2 d2 : ZMod r)
    (h1 : n1 = m1 * n2 + d1) (h2 : n2 = m2 * n3 + d2) :
    n1 = (m1 * m2) * n3 + (m1 * d2 + d1) := by
  rw [h1, h2]; ring

/-- **Affine-scaled union-find root merge**:
if `nx = mx * nrx + ax`, `ny = my * nry + ay`, `nx = c * ny + d`, and `mx ≠ 0`, then
`nrx = (c * my / mx) * nry + (c * ay + d - ax) / mx`. -/
theorem affine_uf_merge (nx ny nrx nry mx ax my ay c d : ZMod r) (hmx : mx ≠ 0)
    (hx : nx = mx * nrx + ax) (hy : ny = my * nry + ay) (hrel : nx = c * ny + d) :
    nrx = (c * my / mx) * nry + (c * ay + d - ax) / mx := by
  field_simp [hmx]
  linear_combination -hx + c * hy + hrel

/-- **Root-component recovery**: if `n = m * 0 + d` and `Q = [n]P`, then `[d]P = Q`. -/
theorem affine_uf_root_solve (P Q : G) (n m d : ZMod r)
    (hQ : Q = ecMul n P) (hrel : n = m * 0 + d) :
    ecMul d P = Q := by
  have hn : n = d := by linear_combination hrel
  rw [← hn, hQ]

end T2501_R50_3
