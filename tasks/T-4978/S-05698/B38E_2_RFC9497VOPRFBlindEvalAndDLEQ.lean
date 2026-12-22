import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B38E_2

def dleqVerify {G : Type*} [AddCommGroup G] (G0 Y M Z T1 T2 : G) (c s : ℤ) : Prop :=
  s • G0 = T1 + c • Y ∧ s • M = T2 + c • Z

/-- RFC 9497 2HashDH VOPRF Blind-Evaluation Unblinding Correctness & Chaum-Pedersen DLEQ
    Completeness + 2-Transcript Special Soundness Theorem over ANY `AddCommGroup G`. -/
theorem rfc9497_voprf_blind_eval_and_dleq_soundness {G : Type*} [AddCommGroup G]
    (G0 T : G) (q : ℤ) (hqG : q • G0 = 0) (hqT : q • T = 0) :
    (∀ k r rInv : ℤ, q ∣ (rInv * r - 1) → rInv • (k • (r • T)) = k • T) ∧
    (∀ (k t c : ℤ) (M : G),
      dleqVerify G0 (k • G0) M (k • M) (t • G0) (t • M) c (t + c * k)) ∧
    (∀ (Y M Z T1 T2 : G) (c1 s1 c2 s2 invDc : ℤ),
      q • Y = 0 → q • M = 0 → q • Z = 0 →
      dleqVerify G0 Y M Z T1 T2 c1 s1 →
      dleqVerify G0 Y M Z T1 T2 c2 s2 →
      q ∣ (invDc * (c1 - c2) - 1) →
      let kHat := invDc * (s1 - s2)
      Y = kHat • G0 ∧ Z = kHat • M) := by
  have hkill : ∀ (P : G) (m : ℤ), q • P = 0 → q ∣ (m - 1) → m • P = P := by
    intro P m hqP ⟨u, hu⟩
    have hm : m = 1 + u * q := by
      calc m = (m - 1) + 1 := by ring
        _ = q * u + 1 := by rw [hu]
        _ = 1 + u * q := by ring
    rw [hm, add_zsmul, one_zsmul, mul_zsmul, hqP, zsmul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro k r rInv hinv
    rw [← mul_zsmul, ← mul_zsmul]
    have hcomm : rInv * k * r = k * (rInv * r) := by ring
    rw [hcomm, mul_zsmul, hkill T (rInv * r) hqT hinv]
  · intro k t c M
    unfold dleqVerify
    constructor
    · rw [add_zsmul, ← mul_zsmul]
    · rw [add_zsmul, ← mul_zsmul]
  · intro Y M Z T1 T2 c1 s1 c2 s2 invDc hqY hqM hqZ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hinv
    dsimp only
    have hdiffG : (s1 - s2) • G0 = (c1 - c2) • Y := by
      rw [sub_zsmul, sub_zsmul, h1a, h2a]; abel
    have hdiffM : (s1 - s2) • M = (c1 - c2) • Z := by
      rw [sub_zsmul, sub_zsmul, h1b, h2b]; abel
    constructor
    · calc Y = (invDc * (c1 - c2)) • Y := (hkill Y _ hqY hinv).symm
        _ = invDc • ((c1 - c2) • Y) := mul_zsmul Y invDc (c1 - c2)
        _ = invDc • ((s1 - s2) • G0) := by rw [← hdiffG]
        _ = (invDc * (s1 - s2)) • G0 := (mul_zsmul G0 invDc (s1 - s2)).symm
    · calc Z = (invDc * (c1 - c2)) • Z := (hkill Z _ hqZ hinv).symm
        _ = invDc • ((c1 - c2) • Z) := mul_zsmul Z invDc (c1 - c2)
        _ = invDc • ((s1 - s2) • M) := by rw [← hdiffM]
        _ = (invDc * (s1 - s2)) • M := (mul_zsmul M invDc (s1 - s2)).symm

end B38E_2
