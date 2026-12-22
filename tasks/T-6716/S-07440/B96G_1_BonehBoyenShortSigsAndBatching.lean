import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B96G_1

/-- `Boneh-Boyen` Weak & Full Short Bilinear Signatures and Constant-Pairing `m`-Signature Batch
    Verification Theorem (Boneh-Boyen, EUROCRYPT 2004 / J. Cryptology 2008). -/
theorem boneh_boyen_short_sigs_and_batching
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (k : ℕ) (x : F) (m inv_xm r : ℕ → F) (G1_g : G1) (G2_g : G2),
      (∀ i, i < k → (x + m i) * inv_xm i = 1) →
      let V := smul2 x G2_g
      let σ := fun i => smul1 (inv_xm i) G1_g
      (∀ i, i < k → e (σ i) (V + smul2 (m i) G2_g) = e G1_g G2_g) ∧
      e (∑ i ∈ Finset.range k, smul1 (r i) (σ i)) V +
        e (∑ i ∈ Finset.range k, smul1 (r i * m i) (σ i)) G2_g =
      smulT (∑ i ∈ Finset.range k, r i) (e G1_g G2_g)) ∧
    (∀ (k : ℕ) (x y : F) (m r_sig inv_s w : ℕ → F) (G1_g : G1) (G2_g : G2),
      (∀ i, i < k → (x + m i + y * r_sig i) * inv_s i = 1) →
      let U := smul2 x G2_g
      let V := smul2 y G2_g
      let σ := fun i => smul1 (inv_s i) G1_g
      (∀ i, i < k → e (σ i) (U + smul2 (m i) G2_g + smul2 (r_sig i) V) = e G1_g G2_g) ∧
      e (∑ i ∈ Finset.range k, smul1 (w i) (σ i)) U +
        e (∑ i ∈ Finset.range k, smul1 (w i * r_sig i) (σ i)) V +
        e (∑ i ∈ Finset.range k, smul1 (w i * m i) (σ i)) G2_g =
      smulT (∑ i ∈ Finset.range k, w i) (e G1_g G2_g)) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_sumL : ∀ (M : ℕ) (f : ℕ → F) (P : G1),
      (∑ i ∈ Finset.range M, smul1 (f i) P) = smul1 (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [h1_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h1_addL]
  have hpair_prod : ∀ (a b : F) (G1_g : G1) (G2_g : G2),
      e (smul1 a G1_g) (smul2 b G2_g) = smulT (a * b) (e G1_g G2_g) := by
    intro a b G1_g G2_g
    calc e (smul1 a G1_g) (smul2 b G2_g)
        = smulT a (e G1_g (smul2 b G2_g)) := he_smulL a G1_g (smul2 b G2_g)
      _ = smulT a (smulT b (e G1_g G2_g)) := by rw [he_smulR]
      _ = smulT (a * b) (e G1_g G2_g) := (hT_mul a b (e G1_g G2_g)).symm
  constructor
  · intro k x m inv_xm r G1_g G2_g hinv V σ
    constructor
    · intro i hi
      dsimp only [σ, V]
      rw [← h2_addL, hpair_prod, mul_comm (inv_xm i), hinv i hi, hT_one]
    · have hs1 : (∑ i ∈ Finset.range k, smul1 (r i) (σ i)) =
          smul1 (∑ i ∈ Finset.range k, r i * inv_xm i) G1_g := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (r i) (inv_xm i) G1_g).symm
      have hs2 : (∑ i ∈ Finset.range k, smul1 (r i * m i) (σ i)) =
          smul1 (∑ i ∈ Finset.range k, r i * m i * inv_xm i) G1_g := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (r i * m i) (inv_xm i) G1_g).symm
      rw [hs1, hs2]
      dsimp only [V]
      rw [hpair_prod, he_smulL, ← hT_addL]
      congr 1
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      calc r i * inv_xm i * x + r i * m i * inv_xm i
          = r i * ((x + m i) * inv_xm i) := by ring
        _ = r i * 1 := by rw [hinv i (Finset.mem_range.mp hi)]
        _ = r i := mul_one (r i)
  · intro k x y m r_sig inv_s w G1_g G2_g hinv U V σ
    constructor
    · intro i hi
      dsimp only [σ, U, V]
      rw [← h2_mul, ← h2_addL, ← h2_addL, hpair_prod]
      have hsc : inv_s i * (x + m i + r_sig i * y) = 1 := by
        calc inv_s i * (x + m i + r_sig i * y) = (x + m i + y * r_sig i) * inv_s i := by ring
          _ = 1 := hinv i hi
      rw [hsc, hT_one]
    · have hs1 : (∑ i ∈ Finset.range k, smul1 (w i) (σ i)) =
          smul1 (∑ i ∈ Finset.range k, w i * inv_s i) G1_g := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (w i) (inv_s i) G1_g).symm
      have hs2 : (∑ i ∈ Finset.range k, smul1 (w i * r_sig i) (σ i)) =
          smul1 (∑ i ∈ Finset.range k, w i * r_sig i * inv_s i) G1_g := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (w i * r_sig i) (inv_s i) G1_g).symm
      have hs3 : (∑ i ∈ Finset.range k, smul1 (w i * m i) (σ i)) =
          smul1 (∑ i ∈ Finset.range k, w i * m i * inv_s i) G1_g := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (w i * m i) (inv_s i) G1_g).symm
      rw [hs1, hs2, hs3]
      dsimp only [U, V]
      rw [hpair_prod, hpair_prod, he_smulL, ← hT_addL, ← hT_addL]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      calc w i * inv_s i * x + w i * r_sig i * inv_s i * y + w i * m i * inv_s i
          = w i * ((x + m i + y * r_sig i) * inv_s i) := by ring
        _ = w i * 1 := by rw [hinv i (Finset.mem_range.mp hi)]
        _ = w i := mul_one (w i)

end B96G_1
