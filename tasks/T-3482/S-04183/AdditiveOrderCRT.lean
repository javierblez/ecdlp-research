import Mathlib.Tactic

/-!
# Exact Order Preservation Under CRT Product Decomposition `G ≃ G₁ × G₂` (D-01)

Original Lean 4 + Mathlib formalization of exact additive-element order laws
across product decompositions `G₁ × G₂` (underlying Pohlig-Hellman CRT splitting
and composite-order elliptic curve group structure `E(F_p) ≅ ℤ/n₁ℤ × ℤ/n₂ℤ`):

1. `prod_addOrderOf_lcm`: for any `a : G₁`, `b : G₂`,
   `addOrderOf (a, b) = Nat.lcm (addOrderOf a) (addOrderOf b)`.
2. `prod_coprime_order_mul`: if `Nat.Coprime (addOrderOf a) (addOrderOf b)`, then
   `addOrderOf (a, b) = addOrderOf a * addOrderOf b`.
3. `prod_equal_order_max`: if `addOrderOf a = n` and `addOrderOf b = n`, then
   `addOrderOf (a, b) = n` (explaining why full `n`-torsion `E[n] ≅ (ℤ/nℤ)^2` has
   exponent `n`, NOT `n^2`!).
4. `prod_subgroup_exponent_bound`: for any `n` with `n • a = 0` and `n • b = 0`,
   `n • (a, b) = 0`.
5. `prod_nsmul_eq_iff`: `k • (a, b) = (0, 0) ↔ addOrderOf a ∣ k ∧ addOrderOf b ∣ k`.
6. `crt_subgroup_zmod_order`: for any `m, n : ℕ` with `m > 0, n > 0`,
   `addOrderOf ((1 : ZMod m), (1 : ZMod n)) = Nat.lcm m n` (and `m * n` when coprime!).
-/

namespace AdditiveOrderCRT

/-- **1. Product-group element order equals `Nat.lcm` of component orders**. -/
theorem prod_addOrderOf_lcm {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (a : G1) (b : G2) :
    addOrderOf (a, b) = Nat.lcm (addOrderOf a) (addOrderOf b) := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Prod.ext
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_left _ _)
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (congr_arg Prod.fst (addOrderOf_nsmul_eq_zero (x := (a, b))))
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (congr_arg Prod.snd (addOrderOf_nsmul_eq_zero (x := (a, b))))

/-- **2. Coprime component orders multiply exactly**. -/
theorem prod_coprime_order_mul {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {a : G1} {b : G2} (hcop : Nat.Coprime (addOrderOf a) (addOrderOf b)) :
    addOrderOf (a, b) = addOrderOf a * addOrderOf b := by
  rw [prod_addOrderOf_lcm, hcop.lcm_eq_mul]

/-- **3. Full `n`-torsion exponent law**: equal orders `n` yield product order `n`. -/
theorem prod_equal_order_max {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {a : G1} {b : G2} {n : ℕ} (ha : addOrderOf a = n) (hb : addOrderOf b = n) :
    addOrderOf (a, b) = n := by
  rw [prod_addOrderOf_lcm, ha, hb, Nat.lcm_self]

/-- **4. Common annihilator lifts to product group**. -/
theorem prod_subgroup_exponent_bound {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {a : G1} {b : G2} {n : ℕ} (ha : n • a = 0) (hb : n • b = 0) :
    n • (a, b) = (0, 0) :=
  Prod.ext ha hb

/-- **5. Simultaneous annihilator characterization**. -/
theorem prod_nsmul_eq_iff {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (a : G1) (b : G2) (k : ℕ) :
    k • (a, b) = (0, 0) ↔ addOrderOf a ∣ k ∧ addOrderOf b ∣ k := by
  constructor
  · intro h
    exact ⟨addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congr_arg Prod.fst h),
           addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congr_arg Prod.snd h)⟩
  · intro ⟨h1, h2⟩
    exact Prod.ext (addOrderOf_dvd_iff_nsmul_eq_zero.mp h1)
                   (addOrderOf_dvd_iff_nsmul_eq_zero.mp h2)

/-- **6. Exact order of `(1, 1)` in `ZMod m × ZMod n`**. -/
theorem crt_subgroup_zmod_order (m n : ℕ) [NeZero m] [NeZero n] :
    addOrderOf ((1 : ZMod m), (1 : ZMod n)) = Nat.lcm m n := by
  rw [prod_addOrderOf_lcm, ZMod.addOrderOf_one, ZMod.addOrderOf_one]

end AdditiveOrderCRT
