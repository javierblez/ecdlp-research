import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B17E_2

/-- LSAG / Monero RingCT ring-closure completeness over ANY `CommRing R` and `R`-module `G`:
    for public key `Y = x • P` and key image `I = x • H`, setting the signer's closing response
    `s = α - c * x` recovers BOTH `L = s • P + c • Y = α • P` and `R = s • H + c • I = α • H`,
    closing the cyclic hash ring cleanly without revealing the signer's index. -/
theorem lsag_ring_closure_completeness {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P H : G) (x α c : R) :
    let Y := x • P
    let I := x • H
    let s := α - c * x
    (s • P + c • Y = α • P) ∧ (s • H + c • I = α • H) := by
  dsimp only
  constructor
  · rw [smul_smul, ← add_smul]
    congr 1; ring
  · rw [smul_smul, ← add_smul]
    congr 1; ring

/-- LSAG / Monero RingCT key-image linkability and Chaum-Pedersen witness extraction over ANY
    field `F` and `F`-module `G`:
    given two forked transcripts `(c1, s1)` and `(c2, s2)` with `c1 ≠ c2` sharing `(L, R)`,
    the extracted discrete logarithm `x = (c1 - c2)⁻¹ * (s2 - s1)` satisfies BOTH
    `Y = x • P` AND `I = x • H` (forcing any two signatures by the same key `x` to emit
    the exact same key image `I = x • H`, enabling double-spend detection). -/
theorem lsag_key_image_soundness_and_linkability {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P H Y I L R_pt : G) (c1 c2 s1 s2 : F) (hne : c1 ≠ c2)
    (hL1 : s1 • P + c1 • Y = L) (hL2 : s2 • P + c2 • Y = L)
    (hR1 : s1 • H + c1 • I = R_pt) (hR2 : s2 • H + c2 • I = R_pt) :
    let x := (c1 - c2)⁻¹ * (s2 - s1)
    (x • P = Y) ∧ (x • H = I) ∧
    (∀ I' : G, x • H = I' → I' = I) := by
  dsimp only
  have hdiff : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hY : (c1 - c2) • Y = (s2 - s1) • P := by
    have heq : s1 • P + c1 • Y = s2 • P + c2 • Y := by rw [hL1, hL2]
    have hsub : (s1 • P + c1 • Y) - (s1 • P + c2 • Y) = (s2 • P + c2 • Y) - (s1 • P + c2 • Y) :=
      congrArg (· - (s1 • P + c2 • Y)) heq
    rw [sub_smul, sub_smul]
    calc c1 • Y - c2 • Y = (s1 • P + c1 • Y) - (s1 • P + c2 • Y) := by abel
      _ = (s2 • P + c2 • Y) - (s1 • P + c2 • Y) := hsub
      _ = s2 • P - s1 • P := by abel
  have hI : (c1 - c2) • I = (s2 - s1) • H := by
    have heq : s1 • H + c1 • I = s2 • H + c2 • I := by rw [hR1, hR2]
    have hsub : (s1 • H + c1 • I) - (s1 • H + c2 • I) = (s2 • H + c2 • I) - (s1 • H + c2 • I) :=
      congrArg (· - (s1 • H + c2 • I)) heq
    rw [sub_smul, sub_smul]
    calc c1 • I - c2 • I = (s1 • H + c1 • I) - (s1 • H + c2 • I) := by abel
      _ = (s2 • H + c2 • I) - (s1 • H + c2 • I) := hsub
      _ = s2 • H - s1 • H := by abel
  have hxP : ((c1 - c2)⁻¹ * (s2 - s1)) • P = Y := by
    calc ((c1 - c2)⁻¹ * (s2 - s1)) • P
        = (c1 - c2)⁻¹ • ((s2 - s1) • P) := by rw [mul_smul]
      _ = (c1 - c2)⁻¹ • ((c1 - c2) • Y) := by rw [← hY]
      _ = ((c1 - c2)⁻¹ * (c1 - c2)) • Y := by rw [smul_smul]
      _ = (1 : F) • Y := by rw [inv_mul_cancel₀ hdiff]
      _ = Y := one_smul F Y
  have hxH : ((c1 - c2)⁻¹ * (s2 - s1)) • H = I := by
    calc ((c1 - c2)⁻¹ * (s2 - s1)) • H
        = (c1 - c2)⁻¹ • ((s2 - s1) • H) := by rw [mul_smul]
      _ = (c1 - c2)⁻¹ • ((c1 - c2) • I) := by rw [← hI]
      _ = ((c1 - c2)⁻¹ * (c1 - c2)) • I := by rw [smul_smul]
      _ = (1 : F) • I := by rw [inv_mul_cancel₀ hdiff]
      _ = I := one_smul F I
  exact ⟨hxP, hxH, fun I' hI' => hI'.symm.trans hxH⟩

end B17E_2
