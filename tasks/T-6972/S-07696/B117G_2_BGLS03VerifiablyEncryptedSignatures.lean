import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B117G_2

/-- `BGLS03` (Boneh-Gentry-Lynn-Shacham, EUROCRYPT 2003) Verifiably Encrypted `BLS` Signatures (`VES`):
    Public Verification, Adjudicator Fair-Exchange Resolution & `N`-Signature Aggregate VES Theorem. -/
theorem bgls03_verifiably_encrypted_signatures
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (x a r : F) (G1_g H_m : G1) (G2_g : G2),
      let PK := smul2 x G2_g
      let APK1 := smul1 a G1_g
      let APK2 := smul2 a G2_g
      let σ := smul1 x H_m
      let ω := σ + smul1 r APK1
      let μ := smul1 r G1_g
      e ω G2_g = e H_m PK + e μ APK2 ∧
      ω - smul1 a μ = σ ∧
      e (ω - smul1 a μ) G2_g = e H_m PK) ∧
    (∀ (N : ℕ) (x r : ℕ → F) (a : F) (G1_g : G1) (H : ℕ → G1) (G2_g : G2),
      let PK := fun i => smul2 (x i) G2_g
      let APK1 := smul1 a G1_g
      let APK2 := smul2 a G2_g
      let ω := fun i => smul1 (x i) (H i) + smul1 (r i) APK1
      let μ := fun i => smul1 (r i) G1_g
      let Ω := ∑ i ∈ Finset.range N, ω i
      let Μ := ∑ i ∈ Finset.range N, μ i
      e Ω G2_g = (∑ i ∈ Finset.range N, e (H i) (PK i)) + e Μ APK2 ∧
      Ω - smul1 a Μ = ∑ i ∈ Finset.range N, smul1 (x i) (H i) ∧
      e (Ω - smul1 a Μ) G2_g = ∑ i ∈ Finset.range N, e (H i) (PK i)) := by
  have h1_zeroR : ∀ c : F, smul1 c 0 = 0 := fun c => by
    have h := h1_addR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 c 0) (by rw [add_zero]; exact h.symm)
  have h1_sumR : ∀ (c : F) (K : ℕ) (f : ℕ → G1),
      smul1 c (∑ i ∈ Finset.range K, f i) = ∑ i ∈ Finset.range K, smul1 c (f i) := by
    intro c K f
    induction K with
    | zero => simp [h1_zeroR]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_addR, ih]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (K : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range K, f i) Q = ∑ i ∈ Finset.range K, e (f i) Q := by
    intro K f Q
    induction K with
    | zero => simp [he_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  constructor
  · intro x a r G1_g H_m G2_g PK APK1 APK2 σ ω μ
    have hres : ω - smul1 a μ = σ := by
      dsimp only [ω, μ, APK1]
      rw [← h1_mul r a G1_g, ← h1_mul a r G1_g, mul_comm r a]
      abel
    refine ⟨?_, hres, ?_⟩
    · dsimp only [ω, σ, APK1, PK, μ, APK2]
      rw [he_addL, he_smulL, he_smulR, he_smulL, he_smulL, he_smulL, he_smulR]
    · rw [hres]
      dsimp only [σ, PK]
      rw [he_smulL, he_smulR]
  · intro N x r a G1_g H G2_g PK APK1 APK2 ω μ Ω Μ
    have hres : Ω - smul1 a Μ = ∑ i ∈ Finset.range N, smul1 (x i) (H i) := by
      dsimp only [Ω, Μ, ω, μ, APK1]
      rw [Finset.sum_add_distrib, h1_sumR]
      have hbl : (∑ i ∈ Finset.range N, smul1 a (smul1 (r i) G1_g)) =
          ∑ i ∈ Finset.range N, smul1 (r i) (smul1 a G1_g) :=
        Finset.sum_congr rfl fun i _ => by rw [← h1_mul, ← h1_mul, mul_comm a (r i)]
      rw [hbl]; abel
    refine ⟨?_, hres, ?_⟩
    · dsimp only [Ω, Μ, ω, μ, APK1, PK, APK2]
      rw [he_sumL, he_sumL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_addL, he_smulL, he_smulR, he_smulL, he_smulL, he_smulL, he_smulR]
    · rw [hres, he_sumL]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [PK]; rw [he_smulL, he_smulR]

end B117G_2
