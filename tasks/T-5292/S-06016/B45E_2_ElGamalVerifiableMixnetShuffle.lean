import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Abel

namespace B45E_2

open Finset

def elgEnc {G : Type*} [AddCommGroup G] (G0 PK M : G) (r : ℤ) : G × G :=
  (r • G0, M + r • PK)

def elgDec {G : Type*} [AddCommGroup G] (x : ℤ) (ct : G × G) : G :=
  ct.2 - x • ct.1

def elgReenc {G : Type*} [AddCommGroup G] (G0 PK : G) (ct : G × G) (ρ : ℤ) : G × G :=
  (ct.1 + ρ • G0, ct.2 + ρ • PK)

private theorem sum_zsmul_left {α G : Type*} [AddCommGroup G] (S : Finset α) (f : α → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

/-- ElGamal Verifiable Mixnet Re-Encryption Shuffle over ANY `AddCommGroup G` & `Equiv.Perm α`:
    Decryption Invariance, Permutation-Invariant Batch Homomorphism & Chaum-Pedersen Completeness. -/
theorem elgamal_verifiable_mixnet_shuffle
    {α G : Type*} [Fintype α] [AddCommGroup G]
    (G0 : G) (x : ℤ) (σ : Equiv.Perm α) (m : α → G) (r ρ : α → ℤ) :
    let PK := x • G0
    let inp : α → G × G := fun i => elgEnc G0 PK (m i) (r i)
    let out : α → G × G := fun i => elgReenc G0 PK (inp (σ i)) (ρ i)
    (∀ i : α, elgDec x (out i) = m (σ i)) ∧
    ((∑ i : α, (out i).1) = (∑ i : α, (r i + ρ i)) • G0) ∧
    ((∑ i : α, (out i).2) = (∑ i : α, m i) + (∑ i : α, (r i + ρ i)) • PK) ∧
    (∀ (ct : G × G) (ρ0 k c : ℤ),
      let ct' := elgReenc G0 PK ct ρ0
      let s := k + c * ρ0
      s • G0 = k • G0 + c • (ct'.1 - ct.1) ∧ s • PK = k • PK + c • (ct'.2 - ct.2)) := by
  dsimp only
  have hperm_m : ∑ i : α, m (σ i) = ∑ i : α, m i := Equiv.sum_comp σ m
  have hperm_r : ∑ i : α, r (σ i) = ∑ i : α, r i := Equiv.sum_comp σ r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold elgDec elgReenc elgEnc; dsimp only
    rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        mul_comm x (r (σ i)), mul_comm x (ρ i)]
    abel
  · unfold elgReenc elgEnc; dsimp only
    rw [sum_add_distrib, ← sum_zsmul_left, ← sum_zsmul_left, hperm_r, sum_add_distrib, add_zsmul]
  · unfold elgReenc elgEnc; dsimp only
    calc ∑ i : α, (m (σ i) + r (σ i) • (x • G0) + ρ i • (x • G0))
        = (∑ i : α, m (σ i)) + (∑ i : α, r (σ i) • (x • G0)) + (∑ i : α, ρ i • (x • G0)) := by
          rw [sum_add_distrib, sum_add_distrib]
      _ = (∑ i : α, m i) + (∑ i : α, r (σ i)) • (x • G0) + (∑ i : α, ρ i) • (x • G0) := by
          rw [hperm_m, ← sum_zsmul_left, ← sum_zsmul_left]
      _ = (∑ i : α, m i) + (∑ i : α, (r i + ρ i)) • (x • G0) := by
          rw [hperm_r, sum_add_distrib, add_zsmul]; abel
  · intro ct ρ0 k c
    unfold elgReenc; dsimp only
    have h1 : ct.1 + ρ0 • G0 - ct.1 = ρ0 • G0 := by abel
    have h2 : ct.2 + ρ0 • (x • G0) - ct.2 = ρ0 • (x • G0) := by abel
    rw [h1, h2]
    constructor
    · rw [add_zsmul, mul_zsmul]
    · rw [add_zsmul, mul_zsmul]

end B45E_2
