import Mathlib.Tactic

/-!
# Kernel of the Degree-3 Endomorphisms `1 - φ` and `2 + φ` on `j = 0` Curves (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact subgroup kernel laws
for the two ramified degree-3 endomorphisms `π_3 = 1 - φ` and `π_3^ = 2 + φ`
(`π_3^ ∘ π_3 = [3]`) on any group with `φ^2 + φ + 1 = 0` (`T-0104`):

1. `ker_one_minus_phi_is_3tors`: `φ P = P ⇒ 3 • P = 0` (every fixed point of
   `φ` lies strictly inside the 3-torsion subgroup `E[3]`!).
2. `ker_dual_is_3tors`: `2 • P + φ P = 0 ⇒ 3 • P = 0` (kernel of the dual
   degree-3 endomorphism also lies inside `E[3]`!).
3. `ker_eq_on_3tors`: on `E[3]`, `φ P = P ↔ 2 • P + φ P = 0` (the two ramified
   primes `(1 - ω)` and `(1 - ω^2)` coincide on `E[3]` because `(1 - ω)` is
   totally ramified above 3!).
4. `ker_one_minus_phi_addSubgroup`: `{P | φ P = P}` forms an `AddSubgroup G`.
5. `endo_three_comp_eq_3`: `(2 + φ) ((1 - φ) P) = 3 • P` and
   `(1 - φ) ((2 + φ) P) = 3 • P` identically!
6. `endo_three_preserves_order_coprime`: whenever `Nat.Coprime 3 (addOrderOf P)`,
   `addOrderOf (P - φ P) = addOrderOf P` (the degree-3 endomorphism preserves
   every prime-order `r`-torsion subgroup for `r ≠ 3`!).
-/

namespace J0EndoKernelThree

/-- **1. Fixed points of `φ` lie strictly in `E[3]`**. -/
theorem ker_one_minus_phi_is_3tors {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hmin : ∀ P : G, φ (φ P) + φ P + P = 0)
    {P : G} (hfix : φ P = P) : 3 • P = 0 := by
  have h := hmin P
  rw [hfix, hfix] at h
  rw [show (3 : ℕ) = 1 + 1 + 1 by norm_num, add_nsmul, add_nsmul, one_smul]
  exact h

/-- **2. Kernel of `2 + φ` also lies strictly in `E[3]`**. -/
theorem ker_dual_is_3tors {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hmin : ∀ P : G, φ (φ P) + φ P + P = 0)
    {P : G} (hker : 2 • P + φ P = 0) : 3 • P = 0 := by
  have hφP : φ P = -(2 • P) := eq_neg_of_add_eq_zero_right hker
  have hφ2P : φ (φ P) = 4 • P := by
    rw [hφP, map_neg, map_nsmul, hφP, smul_neg, neg_neg, smul_smul]; rfl
  have h := hmin P
  rw [hφ2P, hφP] at h
  have hsum : 4 • P + -(2 • P) + P = 3 • P := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, add_nsmul, one_smul,
        show (2 : ℕ) = 1 + 1 by norm_num, add_nsmul, one_smul]
    abel
  rw [← hsum]; exact h

/-- **3. Ramification coincidence**: on `E[3]`, `φ P = P ↔ 2 • P + φ P = 0`. -/
theorem ker_eq_on_3tors {G : Type*} [AddCommGroup G]
    (φ : G →+ G) {P : G} (h3 : 3 • P = 0) :
    φ P = P ↔ 2 • P + φ P = 0 := by
  have h3exp : 2 • P + P = 0 := by
    rwa [show (2 : ℕ) • P + P = 3 • P by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, one_smul]]
  constructor
  · intro hf; rw [hf]; exact h3exp
  · intro hk
    have : φ P - P = (2 • P + φ P) - (2 • P + P) := by abel
    exact sub_eq_zero.mp (by rw [this, hk, h3exp, sub_self])

/-- **4. Fixed-point locus `ker(1 - φ)` is an `AddSubgroup G`**. -/
def fixedSubgroup {G : Type*} [AddCommGroup G] (φ : G →+ G) : AddSubgroup G where
  carrier := {P : G | φ P = P}
  zero_mem' := map_zero φ
  add_mem' := fun {a b} ha hb => by change φ (a + b) = a + b; rw [map_add, ha, hb]
  neg_mem' := fun {a} ha => by change φ (-a) = -a; rw [map_neg, ha]

/-- **5. Exact dual-endomorphism factorizations** `(2 + φ)(1 - φ) = (1 - φ)(2 + φ) = [3]`. -/
theorem endo_three_comp_eq_3 {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hmin : ∀ P : G, φ (φ P) + φ P + P = 0) (P : G) :
    (2 • (P - φ P) + φ (P - φ P)) = 3 • P ∧
      ((2 • P + φ P) - φ (2 • P + φ P)) = 3 • P := by
  have h := hmin P
  constructor
  · rw [map_sub, two_nsmul, show (3 : ℕ) = 1 + 1 + 1 by norm_num, add_nsmul, add_nsmul, one_smul]
    calc (P - φ P) + (P - φ P) + (φ P - φ (φ P))
        = P + P + P - (φ (φ P) + φ P + P) := by abel
      _ = P + P + P := by rw [h, sub_zero]
  · rw [map_add, map_nsmul, two_nsmul, two_nsmul,
        show (3 : ℕ) = 1 + 1 + 1 by norm_num, add_nsmul, add_nsmul, one_smul]
    calc P + P + φ P - (φ P + φ P + φ (φ P))
        = P + P + P - (φ (φ P) + φ P + P) := by abel
      _ = P + P + P := by rw [h, sub_zero]

/-- **6. `1 - φ` preserves exact element order** for every `r` coprime to 3. -/
theorem endo_three_preserves_order_coprime {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hmin : ∀ P : G, φ (φ P) + φ P + P = 0)
    {P : G} (hcop : Nat.Coprime 3 (addOrderOf P)) :
    addOrderOf (P - φ P) = addOrderOf P := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [smul_sub, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero, sub_self]
  · have hmul : addOrderOf P ∣ 3 * addOrderOf (P - φ P) := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      have h3 := (endo_three_comp_eq_3 φ hmin P).1
      calc (3 * addOrderOf (P - φ P)) • P
          = addOrderOf (P - φ P) • (3 • P) := by rw [mul_comm, mul_smul]
        _ = addOrderOf (P - φ P) • (2 • (P - φ P) + φ (P - φ P)) := by rw [h3]
        _ = 2 • (addOrderOf (P - φ P) • (P - φ P)) +
              φ (addOrderOf (P - φ P) • (P - φ P)) := by
              rw [smul_add, smul_smul, mul_comm _ 2, mul_smul, map_nsmul]
        _ = 0 := by rw [addOrderOf_nsmul_eq_zero, smul_zero, map_zero, add_zero]
    exact hcop.symm.dvd_of_dvd_mul_left hmul

end J0EndoKernelThree