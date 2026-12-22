import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B114G_2

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Gennaro-Goldfeder` (`GG18`/`GG20`) & `CGGMP21` Threshold `ECDSA`:
    `t`-Party `MtA` Share Conversion, Presignature `k•R = G` & Non-Interactive Verification Theorem. -/
theorem gg18_cggmp21_threshold_ecdsa
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (t : ℕ) (a b : ℕ → F) (α β : ℕ → ℕ → F),
      (∀ i < t, ∀ j < t, i ≠ j → a i * b j = α i j + β i j) →
      let share := fun i => a i * b i + ∑ j ∈ (Finset.range t).erase i, (α i j + β j i)
      (∑ i ∈ Finset.range t, share i) =
        (∑ i ∈ Finset.range t, a i) * (∑ j ∈ Finset.range t, b j)) ∧
    (∀ (t : ℕ) (x k γ : ℕ → F) (α β μ ν : ℕ → ℕ → F) (δ_inv m rx s_inv : F) (G : Gp),
      (∀ i < t, ∀ j < t, i ≠ j → k i * γ j = α i j + β i j) →
      (∀ i < t, ∀ j < t, i ≠ j → k i * x j = μ i j + ν i j) →
      let x_tot := ∑ i ∈ Finset.range t, x i
      let k_tot := ∑ i ∈ Finset.range t, k i
      let γ_tot := ∑ i ∈ Finset.range t, γ i
      let δ := fun i => k i * γ i + ∑ j ∈ (Finset.range t).erase i, (α i j + β j i)
      let σ := fun i => k i * x i + ∑ j ∈ (Finset.range t).erase i, (μ i j + ν j i)
      let δ_tot := ∑ i ∈ Finset.range t, δ i
      let Γ := ∑ i ∈ Finset.range t, smul (γ i) G
      let R := smul δ_inv Γ
      let PK := smul x_tot G
      let s_i := fun i => m * k i + rx * σ i
      let s_tot := ∑ i ∈ Finset.range t, s_i i
      δ_tot * δ_inv = 1 →
      s_tot * s_inv = 1 →
      smul k_tot R = G ∧
      s_tot = k_tot * (m + rx * x_tot) ∧
      smul (m * s_inv) G + smul (rx * s_inv) PK = R) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (K : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range K, smul (f i) P) = smul (∑ i ∈ Finset.range K, f i) P := by
    intro K f P
    induction K with
    | zero => simp [hzeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hmta : ∀ (t : ℕ) (a b : ℕ → F) (α β : ℕ → ℕ → F),
      (∀ i < t, ∀ j < t, i ≠ j → a i * b j = α i j + β i j) →
      (∑ i ∈ Finset.range t, (a i * b i + ∑ j ∈ (Finset.range t).erase i, (α i j + β j i))) =
        (∑ i ∈ Finset.range t, a i) * (∑ j ∈ Finset.range t, b j) := by
    intro t a b α β hpair
    have hrhs : (∑ i ∈ Finset.range t, a i) * (∑ j ∈ Finset.range t, b j) =
        ∑ i ∈ Finset.range t, (a i * b i + ∑ j ∈ (Finset.range t).erase i, (α i j + β i j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase (Finset.range t) (fun j => a i * b j) hi]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmem := Finset.mem_erase.mp hj
      exact hpair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hmem.2) hmem.1.symm
    rw [hrhs, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hsplit_L : (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, (α i j + β j i)) =
        (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, α i j) +
        (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, β j i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    have hsplit_R : (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, (α i j + β i j)) =
        (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, α i j) +
        (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, β i j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    rw [hsplit_L, hsplit_R]
    congr 1
    have hpad1 : (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, β j i) =
        ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, if i = j then 0 else β j i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase (Finset.range t) (fun j => if i = j then 0 else β j i) hi,
        if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1.symm]
    have hpad2 : (∑ i ∈ Finset.range t, ∑ j ∈ (Finset.range t).erase i, β i j) =
        ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, if i = j then 0 else β i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase (Finset.range t) (fun j => if i = j then 0 else β i j) hi,
        if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1.symm]
    rw [hpad1, hpad2, sum_range_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  refine ⟨hmta, ?_⟩
  intro t x k γ α β μ ν δ_inv m rx s_inv G hkγ hkx x_tot k_tot γ_tot δ σ δ_tot Γ R PK s_i s_tot hδinv hsinv
  have hδ_eq : δ_tot = k_tot * γ_tot := hmta t k γ α β hkγ
  have hσ_eq : (∑ i ∈ Finset.range t, σ i) = k_tot * x_tot := hmta t k x μ ν hkx
  have hΓ_eq : Γ = smul γ_tot G := hsumL t γ G
  have hR_eq : R = smul (δ_inv * γ_tot) G := by
    dsimp only [R]; rw [hΓ_eq, ← hmul]
  have hkR : smul k_tot R = G := by
    rw [hR_eq, ← hmul]
    have h1 : k_tot * (δ_inv * γ_tot) = 1 := by
      calc k_tot * (δ_inv * γ_tot) = (k_tot * γ_tot) * δ_inv := by ring
        _ = δ_tot * δ_inv := by rw [← hδ_eq]
        _ = 1 := hδinv
    rw [h1, hone]
  have hs_eq : s_tot = k_tot * (m + rx * x_tot) := by
    dsimp only [s_tot, s_i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσ_eq]
    change m * k_tot + rx * (k_tot * x_tot) = k_tot * (m + rx * x_tot)
    ring
  refine ⟨hkR, hs_eq, ?_⟩
  dsimp only [PK]
  rw [← hmul, ← haddL, hR_eq]
  congr 1
  have hkinv : δ_inv * γ_tot = s_inv * (m + rx * x_tot) := by
    calc δ_inv * γ_tot = (δ_inv * γ_tot) * 1 := (mul_one _).symm
      _ = (δ_inv * γ_tot) * (s_tot * s_inv) := by rw [hsinv]
      _ = (δ_inv * γ_tot) * (k_tot * (m + rx * x_tot) * s_inv) := by rw [hs_eq]
      _ = ((k_tot * γ_tot) * δ_inv) * (s_inv * (m + rx * x_tot)) := by ring
      _ = (δ_tot * δ_inv) * (s_inv * (m + rx * x_tot)) := by rw [← hδ_eq]
      _ = 1 * (s_inv * (m + rx * x_tot)) := by rw [hδinv]
      _ = s_inv * (m + rx * x_tot) := one_mul _
  rw [hkinv]; ring

end B114G_2
