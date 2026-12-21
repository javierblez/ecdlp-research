import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace B26F_2

open Finset

private lemma pairing_fsum_left {ι G1 G2 M : Type*} [AddCommGroup G1] [CommMonoid M]
    (e : G1 → G2 → M) (h0 : ∀ Q, e 0 Q = 1)
    (hadd : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (S : Finset ι) (g : ι → G1) (Q0 : G2) :
    e (∑ i ∈ S, g i) Q0 = ∏ i ∈ S, e (g i) Q0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, hadd, ih]

/-- Arbitrary-`Finset` Optimal-Ate Multi-Pairing Shared Final Exponentiation, Single-`G_2` Pairing
    Batching, and CM-Shifted Multi-Pairing Transfer Theorem. -/
theorem multi_pairing_shared_final_exp_and_batch
    {ι G1 G2 M : Type*} [AddCommGroup G1] [CommMonoid M]
    (e : G1 → G2 → M) (h0 : ∀ Q, e 0 Q = 1)
    (hadd : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (S : Finset ι) (f : ι → M) (E : ℕ)
    (P : ι → G1) (Q : ι → G2) (Q0 : G2) (ρ : ι → ℤ)
    (φ1 : G1 → G1) (φ2 : G2 → G2)
    (hcm : ∀ i ∈ S, e (φ1 (P i)) (Q i) = e (P i) (φ2 (Q i))) :
    ((∏ i ∈ S, f i) ^ E = ∏ i ∈ S, (f i) ^ E) ∧
    (∏ i ∈ S, e (ρ i • P i) Q0 = e (∑ i ∈ S, ρ i • P i) Q0) ∧
    (∏ i ∈ S, e (φ1 (P i)) (Q i) = ∏ i ∈ S, e (P i) (φ2 (Q i))) := by
  refine ⟨(prod_pow S E f).symm, (pairing_fsum_left e h0 hadd S (fun i => ρ i • P i) Q0).symm, ?_⟩
  exact prod_congr rfl hcm

end B26F_2
