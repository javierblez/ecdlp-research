import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B43G_2

def schnorrOk {G : Type*} [AddCommGroup G] (G0 P R : G) (c s : ℤ) : Prop :=
  s • G0 = R + c • P

def preSigOk {G : Type*} [AddCommGroup G] (G0 P R T : G) (c sTilde : ℤ) : Prop :=
  sTilde • G0 + T = (R + T) + c • P

/-- Cross-Chain Schnorr Scriptless-Script Atomic Swap Adaptor Protocol: Pre-Signature Completeness,
    Adaptor Completion Soundness & Bidirectional Atomic Witness Extraction over ANY `AddCommGroup G`. -/
theorem schnorr_atomic_swap_adaptor_soundness {G : Type*} [AddCommGroup G] (G0 : G) :
    (∀ (xA xB kA kB t cA cB : ℤ),
      preSigOk G0 (xA • G0) (kA • G0) (t • G0) cA (kA + cA * xA) ∧
      preSigOk G0 (xB • G0) (kB • G0) (t • G0) cB (kB + cB * xB)) ∧
    (∀ (P R : G) (t c sTilde : ℤ),
      preSigOk G0 P R (t • G0) c sTilde →
      schnorrOk G0 P (R + t • G0) c (sTilde + t)) ∧
    (∀ (PA PB RA RB T : G) (cA cB sTildeA sTildeB sA : ℤ),
      preSigOk G0 PA RA T cA sTildeA →
      preSigOk G0 PB RB T cB sTildeB →
      schnorrOk G0 PA (RA + T) cA sA →
      (sA - sTildeA) • G0 = T ∧
      schnorrOk G0 PB (RB + T) cB (sTildeB + (sA - sTildeA))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro xA xB kA kB t cA cB
    constructor
    · unfold preSigOk; rw [add_zsmul, ← mul_zsmul]; abel
    · unfold preSigOk; rw [add_zsmul, ← mul_zsmul]; abel
  · intro P R t c sTilde hpre
    unfold schnorrOk preSigOk at *
    rw [add_zsmul]; exact hpre
  · intro PA PB RA RB T cA cB sTildeA sTildeB sA hpreA hpreB hpubA
    unfold preSigOk schnorrOk at *
    have hT : (sA - sTildeA) • G0 = T := by
      rw [sub_zsmul, hpubA]
      calc RA + T + cA • PA + -(sTildeA • G0)
          = (sTildeA • G0 + T) + -(sTildeA • G0) := by rw [← hpreA]
        _ = T := by abel
    refine ⟨hT, ?_⟩
    rw [add_zsmul, hT]
    exact hpreB

end B43G_2
