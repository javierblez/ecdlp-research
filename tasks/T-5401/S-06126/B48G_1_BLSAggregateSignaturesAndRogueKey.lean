import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B48G_1

open Finset

private theorem pairing_sum_left
    {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he0 : ∀ Q : G2, e 0 Q = 1)
    (headd : ∀ P1 P2 : G1, ∀ Q : G2, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (S : Finset ι) (f : ι → G1) (Q : G2) :
    e (∑ i ∈ S, f i) Q = ∏ i ∈ S, e (f i) Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he0]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, headd, ih]

private theorem pairing_sum_right
    {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he0 : ∀ P : G1, e P 0 = 1)
    (headd : ∀ P : G1, ∀ Q1 Q2 : G2, e P (Q1 + Q2) = e P Q1 * e P Q2)
    (S : Finset ι) (P : G1) (g : ι → G2) :
    e P (∑ i ∈ S, g i) = ∏ i ∈ S, e P (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he0]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, headd, ih]

/-- Boneh-Gentry-Lynn-Shacham (EUROCRYPT 2003) `BLS` Aggregate Signatures, Same-Message Multi-Signatures &
    Explicit Naive Rogue-Key Forgery Attack over ANY Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem bls_aggregate_signatures_and_rogue_key
    {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (G20 : G2)
    (he0L : ∀ Q : G2, e 0 Q = 1)
    (he0R : ∀ P : G1, e P 0 = 1)
    (haddL : ∀ P1 P2 : G1, ∀ Q : G2, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (haddR : ∀ P : G1, ∀ Q1 Q2 : G2, e P (Q1 + Q2) = e P Q1 * e P Q2)
    (hzsmul : ∀ (k : ℤ) (P : G1) (Q : G2), e (k • P) Q = e P (k • Q)) :
    (∀ (S : Finset ι) (sk : ι → ℤ) (H : ι → G1),
      e (∑ i ∈ S, (sk i) • H i) G20 = ∏ i ∈ S, e (H i) ((sk i) • G20)) ∧
    (∀ (S : Finset ι) (sk : ι → ℤ) (H0 : G1),
      e (∑ i ∈ S, (sk i) • H0) G20 = e H0 (∑ i ∈ S, (sk i) • G20)) ∧
    (∀ (PK_hon : G2) (s_adv : ℤ) (H0 : G1),
      let PK_adv := s_adv • G20 - PK_hon
      let sig_forge := s_adv • H0
      e sig_forge G20 = e H0 (PK_hon + PK_adv)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S sk H
    rw [pairing_sum_left e he0L haddL S _ G20]
    exact prod_congr rfl fun i _ => hzsmul (sk i) (H i) G20
  · intro S sk H0
    rw [pairing_sum_left e he0L haddL S _ G20, pairing_sum_right e he0R haddR S H0 _]
    exact prod_congr rfl fun i _ => hzsmul (sk i) H0 G20
  · intro PK_hon s_adv H0
    dsimp only
    have hpk : PK_hon + (s_adv • G20 - PK_hon) = s_adv • G20 := by abel
    rw [hpk, hzsmul]

end B48G_1
