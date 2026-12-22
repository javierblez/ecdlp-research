import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace B34G_1

open Finset

private lemma pairing_sum1 {G1 G2 GT ι : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (he0 : ∀ Q, e 0 Q = 1) (he_add : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (S : Finset ι) (f : ι → G1) (Q : G2) :
    e (∑ i ∈ S, f i) Q = ∏ i ∈ S, e (f i) Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he0]
  | @insert x s hx ih => rw [sum_insert hx, he_add, ih, prod_insert hx]

private lemma pairing_sum2 {G1 G2 GT ι : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (he0 : ∀ P, e P 0 = 1) (he_add : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 * e P Q2)
    (S : Finset ι) (P : G1) (g : ι → G2) :
    e P (∑ i ∈ S, g i) = ∏ i ∈ S, e P (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he0]
  | @insert x s hx ih => rw [sum_insert hx, he_add, ih, prod_insert hx]

/-- `BLS` Same-Message & Distinct-Message Aggregate Signature Verification & Exact Rogue-Key
    Cancellation Algebra Theorem over ANY bilinear pairing `e : G1 → G2 → GT` and `Finset ι`. -/
theorem bls_aggregation_and_rogue_key_cancellation
    {G1 G2 GT ι : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_add1 : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (he_add2 : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 * e P Q2)
    (he_zsmul1 : ∀ (k : ℤ) P Q, e (k • P) Q = (e P Q) ^ k)
    (he_zsmul2 : ∀ (k : ℤ) P Q, e P (k • Q) = (e P Q) ^ k)
    (G2_gen : G2) (H0 : G1) (Hm : ι → G1) (S : Finset ι) (sk : ι → ℤ) (sk_adv : ℤ) :
    let pk : ι → G2 := fun i => sk i • G2_gen
    let pk_adv : G2 := sk_adv • G2_gen - ∑ i ∈ S, pk i
    (e (∑ i ∈ S, sk i • H0) G2_gen = e H0 (∑ i ∈ S, pk i)) ∧
    (e (∑ i ∈ S, sk i • Hm i) G2_gen = ∏ i ∈ S, e (Hm i) (pk i)) ∧
    (e (sk_adv • H0) G2_gen = e H0 (pk_adv + ∑ i ∈ S, pk i)) := by
  dsimp only
  have he0_1 : ∀ Q, e 0 Q = 1 := fun Q => by
    have h := he_zsmul1 0 H0 Q; rw [zero_zsmul, zpow_zero] at h; exact h
  have he0_2 : ∀ P, e P 0 = 1 := fun P => by
    have h := he_zsmul2 0 P G2_gen; rw [zero_zsmul, zpow_zero] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [pairing_sum1 e he0_1 he_add1, pairing_sum2 e he0_2 he_add2]
    refine prod_congr rfl (fun i _ => ?_)
    rw [he_zsmul1, he_zsmul2]
  · rw [pairing_sum1 e he0_1 he_add1]
    refine prod_congr rfl (fun i _ => ?_)
    rw [he_zsmul1, he_zsmul2]
  · have hcancel : sk_adv • G2_gen - (∑ i ∈ S, sk i • G2_gen) + ∑ i ∈ S, sk i • G2_gen =
        sk_adv • G2_gen := by abel
    rw [hcancel, he_zsmul1, he_zsmul2]

end B34G_1
