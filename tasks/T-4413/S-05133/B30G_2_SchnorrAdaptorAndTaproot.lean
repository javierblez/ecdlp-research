import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B30G_2

/-- Poelstra (2017) Schnorr Adaptor Signatures (Pre-Sign, Adapt, Extract) & BIP-341 Taproot
    Key-Tweaking Homomorphism Theorem over ANY `AddCommGroup G`. -/
theorem schnorr_adaptor_and_taproot_tweaking {G : Type*} [AddCommGroup G]
    (G0 : G) (sk k t c h : ℤ) :
    let P := sk • G0
    let R := k • G0
    let T := t • G0
    let s' := k + c * sk
    let s := s' + t
    let Q := P + h • G0
    let sTap := k + c * (sk + h)
    (s' • G0 = R + c • P) ∧
    (s • G0 = (R + T) + c • P) ∧
    (s - s' = t ∧ (s - s') • G0 = T) ∧
    (Q = (sk + h) • G0 ∧ sTap • G0 = R + c • Q) := by
  dsimp only
  refine ⟨?_, ?_, ⟨by ring, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [add_zsmul, mul_zsmul]
  · rw [add_zsmul, add_zsmul, mul_zsmul]; abel
  · have hd : k + c * sk + t - (k + c * sk) = t := by ring
    rw [hd]
  · rw [add_zsmul]
  · rw [add_zsmul, mul_zsmul, add_zsmul]

end B30G_2
