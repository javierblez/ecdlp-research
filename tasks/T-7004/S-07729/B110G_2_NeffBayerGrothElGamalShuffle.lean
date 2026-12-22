import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B110G_2

/-- `Neff` (CCS 2001) & `Bayer-Groth` (EUROCRYPT 2012) Verifiable `ElGamal` Re-Encryption Mix-Net Shuffle:
    `K`-Hop Decryption Invariance, Multi-Exponentiation Shuffle Check & Known-Product Polynomial Theorem. -/
theorem neff_bayer_groth_elgamal_shuffle
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (sk : F) (G : Gp) :
    let PK := smul sk G
    (∀ (K : ℕ) (r0 : F) (ρ : ℕ → F) (M : Gp),
      let C_fin := smul r0 G + ∑ s ∈ Finset.range K, smul (ρ s) G
      let D_fin := (M + smul r0 PK) + ∑ s ∈ Finset.range K, smul (ρ s) PK
      D_fin - smul sk C_fin = M) ∧
    (∀ (N : ℕ) (π π_inv : ℕ → ℕ) (C D : ℕ → Gp) (ρ e : ℕ → F),
      (∀ i < N, π i < N) →
      (∀ i < N, π_inv i < N) →
      (∀ i < N, π_inv (π i) = i) →
      (∀ i < N, π (π_inv i) = i) →
      let C' := fun j => C (π j) + smul (ρ j) G
      let D' := fun j => D (π j) + smul (ρ j) PK
      (∑ j ∈ Finset.range N, smul (e (π j)) (C' j)) =
        (∑ i ∈ Finset.range N, smul (e i) (C i)) +
        smul (∑ j ∈ Finset.range N, e (π j) * ρ j) G ∧
      (∑ j ∈ Finset.range N, smul (e (π j)) (D' j)) =
        (∑ i ∈ Finset.range N, smul (e i) (D i)) +
        smul (∑ j ∈ Finset.range N, e (π j) * ρ j) PK) ∧
    (∀ (N : ℕ) (π π_inv : ℕ → ℕ) (f : ℕ → F) (x y z : F),
      (∀ i < N, π i < N) →
      (∀ i < N, π_inv i < N) →
      (∀ i < N, π_inv (π i) = i) →
      (∀ i < N, π (π_inv i) = i) →
      (∏ j ∈ Finset.range N, (x * f (π j) + y - z)) =
        ∏ i ∈ Finset.range N, (x * f i + y - z)) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (g : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (g i) P) = smul (∑ i ∈ Finset.range M, g i) P := by
    intro M g P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  intro PK
  refine ⟨?_, ?_, ?_⟩
  · intro K r0 ρ M C_fin D_fin
    dsimp only [C_fin, D_fin, PK]
    rw [hsumL, hsumL, ← haddL, ← hmul sk (r0 + ∑ s ∈ Finset.range K, ρ s),
      mul_comm sk, hmul _ sk G, haddL]
    abel
  · intro N π π_inv C D ρ e hπ hπi hLR hRL C' D'
    have hperm : ∀ (g : ℕ → Gp),
        (∑ j ∈ Finset.range N, g (π j)) = ∑ i ∈ Finset.range N, g i := fun g =>
      Finset.sum_nbij' π π_inv
        (fun a ha => Finset.mem_range.mpr (hπ a (Finset.mem_range.mp ha)))
        (fun b hb => Finset.mem_range.mpr (hπi b (Finset.mem_range.mp hb)))
        (fun a ha => hLR a (Finset.mem_range.mp ha))
        (fun b hb => hRL b (Finset.mem_range.mp hb))
        (fun _ _ => rfl)
    constructor
    · dsimp only [C']
      have hexp : (∑ j ∈ Finset.range N, smul (e (π j)) (C (π j) + smul (ρ j) G)) =
          (∑ j ∈ Finset.range N, smul (e (π j)) (C (π j))) +
          (∑ j ∈ Finset.range N, smul (e (π j) * ρ j) G) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [haddR, ← hmul]
      rw [hexp, hsumL, hperm (fun i => smul (e i) (C i))]
    · dsimp only [D']
      have hexp : (∑ j ∈ Finset.range N, smul (e (π j)) (D (π j) + smul (ρ j) PK)) =
          (∑ j ∈ Finset.range N, smul (e (π j)) (D (π j))) +
          (∑ j ∈ Finset.range N, smul (e (π j) * ρ j) PK) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [haddR, ← hmul]
      rw [hexp, hsumL, hperm (fun i => smul (e i) (D i))]
  · intro N π π_inv f x y z hπ hπi hLR hRL
    exact Finset.prod_nbij' π π_inv
      (fun a ha => Finset.mem_range.mpr (hπ a (Finset.mem_range.mp ha)))
      (fun b hb => Finset.mem_range.mpr (hπi b (Finset.mem_range.mp hb)))
      (fun a ha => hLR a (Finset.mem_range.mp ha))
      (fun b hb => hRL b (Finset.mem_range.mp hb))
      (fun _ _ => rfl)

end B110G_2
