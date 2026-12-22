import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B120G_1

/-- `Boneh-Sahai-Waters` (`BSW06`, EUROCRYPT 2006) `O(√N)` Pairing Traitor Tracing (`PLBE` Grid):
    Authorized Decryption, Revoked-Column Mask Dichotomy & `m^2`-Step Hybrid Telescoping Theorem. -/
theorem bsw06_pairing_traitor_tracing
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (α r c s w : F) (G1_g : G1) (G2_g : G2) (M : GT),
      let K1 := smul1 (α + r * c) G1_g
      let K2 := smul1 r G1_g
      let R := smul2 s G2_g
      let H := M + smulT (s * α) (e G1_g G2_g)
      let Q := smul2 (s * c + w) G2_g
      H - (e K1 R - e K2 Q) = M + smulT (r * w) (e G1_g G2_g)) ∧
    (∀ (α r c s : F) (G1_g : G1) (G2_g : G2) (M : GT),
      let K1 := smul1 (α + r * c) G1_g
      let K2 := smul1 r G1_g
      let R := smul2 s G2_g
      let H := M + smulT (s * α) (e G1_g G2_g)
      let Q := smul2 (s * c) G2_g
      H - (e K1 R - e K2 Q) = M) ∧
    (∀ (m : ℕ) (p : ℕ → ℤ),
      (∑ k ∈ Finset.range (m * m), (p k - p (k + 1))) = p 0 - p (m * m)) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hdich : ∀ (α r c s w : F) (G1_g : G1) (G2_g : G2) (M : GT),
      (M + smulT (s * α) (e G1_g G2_g)) -
        (e (smul1 (α + r * c) G1_g) (smul2 s G2_g) - e (smul1 r G1_g) (smul2 (s * c + w) G2_g)) =
        M + smulT (r * w) (e G1_g G2_g) := by
    intro α r c s w G1_g G2_g M
    rw [he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul]
    have h1 : (α + r * c) * s = s * α + r * (s * c) := by ring
    have h2 : r * (s * c + w) = r * (s * c) + r * w := by ring
    rw [h1, h2, hT_addL, hT_addL]
    abel
  refine ⟨hdich, ?_, ?_⟩
  · intro α r c s G1_g G2_g M K1 K2 R H Q
    have h := hdich α r c s 0 G1_g G2_g M
    simp only [add_zero, mul_zero, hT_zeroL] at h
    exact h
  · intro m p
    have htel : ∀ (N : ℕ), (∑ k ∈ Finset.range N, (p k - p (k + 1))) = p 0 - p N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    exact htel (m * m)

end B120G_1
