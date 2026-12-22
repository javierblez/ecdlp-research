import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B34A_2

open Finset

/-- Boneh-Boyen-Shacham (CRYPTO 2004) / `BBS+` (Au-Susilo-Mu 2006) Multi-Message Short Group
    Signature Verification & Unlinkable Randomized Presentation Completeness Theorem over ANY
    bilinear pairing `e : G1 → G2 → GT`. -/
theorem bbs_plus_signature_and_randomized_presentation
    {G1 G2 GT ι : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_add1 : ∀ P Q R, e (P + Q) R = e P R * e Q R)
    (he_add2 : ∀ P Q R, e P (Q + R) = e P Q * e P R)
    (he_zsmul1 : ∀ (k : ℤ) P Q, e (k • P) Q = (e P Q) ^ k)
    (he_zsmul2 : ∀ (k : ℤ) P Q, e P (k • Q) = (e P Q) ^ k)
    (G0 H0 : G1) (H : ι → G1) (G2_gen : G2) (S : Finset ι)
    (m : ι → ℤ) (r x e_sig s u v r1 : ℤ)
    (hrG : ∀ P : G1, r • P = 0)
    (hinv : u * (x + e_sig) + v * r = 1) :
    let B := G0 + s • H0 + ∑ i ∈ S, m i • H i
    let W := x • G2_gen
    let A := u • B
    let A' := r1 • A
    let A_bar := r1 • B - (r1 * e_sig) • A
    (e A (W + e_sig • G2_gen) = e B G2_gen) ∧
    (e A' W = e A_bar G2_gen) := by
  dsimp only
  set B := G0 + s • H0 + ∑ i ∈ S, m i • H i
  set W := x • G2_gen
  set A := u • B
  have hB_rec : (x + e_sig) • A = B := by
    dsimp only [A]
    calc (x + e_sig) • (u • B) = (u * (x + e_sig)) • B := by rw [← mul_zsmul, mul_comm]
      _ = (u * (x + e_sig)) • B + (v * r) • B := by rw [mul_zsmul B v r, hrG B, zsmul_zero, add_zero]
      _ = (u * (x + e_sig) + v * r) • B := (add_zsmul B _ _).symm
      _ = (1 : ℤ) • B := by rw [hinv]
      _ = B := one_zsmul B
  have he_neg1 : ∀ P Q, e (-P) Q = (e P Q)⁻¹ := fun P Q => by
    have h1 : (-P) = (-1 : ℤ) • P := by rw [neg_one_zsmul]
    rw [h1, he_zsmul1, zpow_neg_one]
  constructor
  · calc e A (W + e_sig • G2_gen)
        = e A W * e A (e_sig • G2_gen) := he_add2 _ _ _
      _ = (e A G2_gen) ^ x * (e A G2_gen) ^ e_sig := by rw [he_zsmul2, he_zsmul2]
      _ = (e A G2_gen) ^ (x + e_sig) := (zpow_add _ _ _).symm
      _ = e ((x + e_sig) • A) G2_gen := (he_zsmul1 _ _ _).symm
      _ = e B G2_gen := by rw [hB_rec]
  · have hAbar : r1 • B - (r1 * e_sig) • A = (r1 * x) • A := by
      calc r1 • B - (r1 * e_sig) • A
          = r1 • ((x + e_sig) • A) - (r1 * e_sig) • A := by rw [hB_rec]
        _ = (r1 * (x + e_sig)) • A - (r1 * e_sig) • A := by rw [← mul_zsmul]
        _ = (r1 * (x + e_sig) - r1 * e_sig) • A := by rw [sub_zsmul]; abel
        _ = (r1 * x) • A := by congr 1; ring
    rw [hAbar]
    calc e (r1 • A) (x • G2_gen)
        = (e (r1 • A) G2_gen) ^ x := he_zsmul2 _ _ _
      _ = ((e A G2_gen) ^ r1) ^ x := by rw [he_zsmul1]
      _ = (e A G2_gen) ^ (r1 * x) := (zpow_mul _ _ _).symm
      _ = e ((r1 * x) • A) G2_gen := (he_zsmul1 _ _ _).symm

end B34A_2
