import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B96G_2

def hopSecret {F : Type*} [CommRing F] (t0 : F) (y : ℕ → F) (i : ℕ) : F :=
  t0 + ∑ j ∈ Finset.range i, y j

/-- Scriptless Multi-Hop Adaptor Payment Channel Locks: Pre-Signature Verification, Witness Extraction &
    `H`-Hop Atomic Backwards Peeling Cascade Theorem (Malavolta et al., NDSS 2019). -/
theorem multihop_scriptless_adaptor_locks
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (H : ℕ) (t0 : F) (y sk k c : ℕ → F) (G : Gp) :
    let T_sc := fun i => hopSecret t0 y i
    let T_pt := fun i => smul (T_sc i) G
    let Y := fun i => smul (sk i) G
    let R := fun i => smul (k i) G
    let s_tilde := fun i => k i + c i * sk i
    let s_adapt := fun i => s_tilde i + T_sc i
    (∀ i,
      smul (s_tilde i) G + T_pt i = (R i + T_pt i) + smul (c i) (Y i) ∧
      smul (s_adapt i) G = (R i + T_pt i) + smul (c i) (Y i)) ∧
    (∀ i,
      s_adapt i - s_tilde i = T_sc i ∧
      smul (s_adapt i - s_tilde i) G = T_pt i) ∧
    (∀ i,
      T_sc (i + 1) - y i = T_sc i ∧
      smul (T_sc (i + 1) - y i) G = T_pt i) ∧
    T_sc H - T_sc 0 = ∑ j ∈ Finset.range H, y j := by
  intro T_sc T_pt Y R s_tilde s_adapt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hpre : smul (s_tilde i) G + T_pt i = (R i + T_pt i) + smul (c i) (Y i) := by
      dsimp only [s_tilde, T_pt, R, Y]
      rw [haddL, hmul]; abel
    refine ⟨hpre, ?_⟩
    dsimp only [s_adapt]
    rw [haddL]
    exact hpre
  · intro i
    have hdiff : s_adapt i - s_tilde i = T_sc i := by dsimp only [s_adapt]; ring
    exact ⟨hdiff, by rw [hdiff]⟩
  · intro i
    have hpeel : T_sc (i + 1) - y i = T_sc i := by
      dsimp only [T_sc, hopSecret]
      rw [Finset.sum_range_succ]; ring
    exact ⟨hpeel, by rw [hpeel]⟩
  · dsimp only [T_sc, hopSecret]
    simp

end B96G_2
