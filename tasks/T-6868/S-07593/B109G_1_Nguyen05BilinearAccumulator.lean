import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B109G_1

/-- `Nguyen` (CT-RSA 2005) & `Damgård-Triandopoulos` Dynamic Universal Bilinear Accumulator:
    Membership, Bézout Non-Membership, Subset Batching & Trapdoor-Free Witness Update Theorem. -/
theorem nguyen05_bilinear_accumulator
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q))
    (s : F) (x : ℕ → F) (G1_g : G1) (G2_g : G2) :
    let Acc := fun (S : Finset ℕ) => smul1 (∏ j ∈ S, (s + x j)) G1_g
    let Wit := fun (S : Finset ℕ) (i : ℕ) => smul1 (∏ j ∈ S.erase i, (s + x j)) G1_g
    (∀ (S : Finset ℕ) (i : ℕ), i ∈ S →
      e (Wit S i) (smul2 (s + x i) G2_g) = e (Acc S) G2_g) ∧
    (∀ (S : Finset ℕ) (y a d : F),
      a * (∏ j ∈ S, (s + x j)) + d * (s + y) = 1 →
      e (Acc S) (smul2 a G2_g) + smulT d (e G1_g (smul2 (s + y) G2_g)) = e G1_g G2_g) ∧
    (∀ (S T : Finset ℕ), T ⊆ S →
      e (smul1 (∏ j ∈ S \ T, (s + x j)) G1_g) (smul2 (∏ j ∈ T, (s + x j)) G2_g) = e (Acc S) G2_g) ∧
    (∀ (S : Finset ℕ) (u i : ℕ), u ∉ S → i ∈ S →
      Acc (insert u S) = smul1 (s + x u) (Acc S) ∧
      Wit (insert u S) i = Acc S + smul1 (x u - x i) (Wit S i)) := by
  intro Acc Wit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S i hi
    dsimp only [Wit, Acc]
    rw [he_smulL, he_smulR, he_smulL, ← hT_mul, mul_comm,
      Finset.mul_prod_erase S (fun j => s + x j) hi]
  · intro S y a d hbez
    dsimp only [Acc]
    rw [he_smulL, he_smulR, he_smulR, ← hT_mul, ← hT_mul, ← hT_addL, mul_comm (∏ j ∈ S, (s + x j)) a,
      hbez, hT_one]
  · intro S T hTS
    dsimp only [Acc]
    rw [he_smulL, he_smulR, he_smulL, ← hT_mul, Finset.prod_sdiff hTS]
  · intro S u i hu hi
    have hne : i ≠ u := fun h => hu (h ▸ hi)
    constructor
    · dsimp only [Acc]
      rw [Finset.prod_insert hu, h1_mul]
    · dsimp only [Wit, Acc]
      have herase : (insert u S).erase i = insert u (S.erase i) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hki, rfl | hkS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hki, hkS⟩
        · rintro (rfl | ⟨hki, hkS⟩)
          · exact ⟨hne.symm, Or.inl rfl⟩
          · exact ⟨hki, Or.inr hkS⟩
      have hu_er : u ∉ S.erase i := fun h => hu (Finset.mem_erase.mp h).2
      rw [herase, Finset.prod_insert hu_er, ← h1_mul, ← h1_addL]
      congr 1
      rw [← Finset.mul_prod_erase S (fun j => s + x j) hi]
      ring

end B109G_1
