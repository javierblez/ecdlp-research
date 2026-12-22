import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace B64G_2

open Finset

private theorem sum_smul_g {α F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset α) (f : α → F) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, f i • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, add_smul, ih]

private theorem smul_sum_g {α F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset α) (c : F) (f : α → G) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, smul_add, ih]

/-- `ROAST` (Ruffing-Ronge-Jin-Schneider-Schröder, CCS 2022) Asynchronous Robust Threshold Schnorr Signing:
    Share Verification, Session Aggregation Completeness, Exact Fault Attribution & Responsive-Quorum Progress. -/
theorem roast_asynchronous_threshold_signing
    {ι F G : Type*} [DecidableEq ι] [Field F] [AddCommGroup G] [Module F G]
    (g : G) (S : Finset ι) (lam sk d e rho : ι → F) (c : F) (PK : G) :
    let PKi : ι → G := fun i => sk i • g
    let Ri : ι → G := fun i => (d i + rho i * e i) • g
    (∀ i : ι, (d i + rho i * e i + c * (lam i * sk i)) • g = Ri i + c • (lam i • PKi i)) ∧
    (∀ (s : ι → F), (∑ i ∈ S, lam i • PKi i) = PK →
      (∀ i ∈ S, s i • g = Ri i + c • (lam i • PKi i)) →
      (∑ i ∈ S, s i) • g = (∑ i ∈ S, Ri i) + c • PK) ∧
    (∀ (s : ι → F), (∑ i ∈ S, lam i • PKi i) = PK →
      (∑ i ∈ S, s i) • g ≠ (∑ i ∈ S, Ri i) + c • PK →
      ∃ i ∈ S, s i • g ≠ Ri i + c • (lam i • PKi i)) ∧
    (∀ (U H M : Finset ι) (t : ℕ), H ⊆ U → Disjoint H M → t ≤ H.card → t ≤ (U \ M).card) := by
  dsimp only
  have hshare : ∀ i : ι,
      (d i + rho i * e i + c * (lam i * sk i)) • g =
        (d i + rho i * e i) • g + c • (lam i • (sk i • g)) := by
    intro i
    rw [add_smul, ← mul_smul, ← mul_smul, mul_assoc]
  have hagg : ∀ (s : ι → F), (∑ i ∈ S, lam i • (sk i • g)) = PK →
      (∀ i ∈ S, s i • g = (d i + rho i * e i) • g + c • (lam i • (sk i • g))) →
      (∑ i ∈ S, s i) • g = (∑ i ∈ S, (d i + rho i * e i) • g) + c • PK := by
    intro s hPK hall
    rw [sum_smul_g, sum_congr rfl hall, sum_add_distrib, ← smul_sum_g, hPK]
  refine ⟨hshare, hagg, ?_, ?_⟩
  · intro s hPK hfail
    by_contra hnone
    apply hfail
    apply hagg s hPK
    intro i hi
    by_contra hne
    exact hnone ⟨i, hi, hne⟩
  · intro U H M t hHU hdisj ht
    have hsub : H ⊆ U \ M := by
      intro x hx
      exact mem_sdiff.mpr ⟨hHU hx, Finset.disjoint_left.mp hdisj hx⟩
    exact le_trans ht (card_le_card hsub)

end B64G_2
