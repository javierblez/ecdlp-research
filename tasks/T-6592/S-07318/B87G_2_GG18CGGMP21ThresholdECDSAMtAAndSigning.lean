import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B87G_2

/-- `GG18` / `CGGMP21` `t`-Party Threshold ECDSA: Pairwise Multiplicative-to-Additive (`MtA`) Conversion,
    Presigning Nonce Inversion & Online ECDSA Signature Assembly Theorem (CCS 2018 / CCS 2020). -/
theorem gg18_cggmp21_threshold_ecdsa_mta_and_signing
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P)
    (t : ℕ) (x k γ : ℕ → F) (α β μ ν : ℕ → ℕ → F) (m r δ_inv s_inv : F) (G : Gp)
    (hmta_γ : ∀ i, i < t → ∀ j, j < t → α i j + β i j = k i * γ j)
    (hmta_x : ∀ i, i < t → ∀ j, j < t → μ i j + ν i j = k i * x j) :
    let sk := ∑ i ∈ Finset.range t, x i
    let k_tot := ∑ i ∈ Finset.range t, k i
    let γ_tot := ∑ i ∈ Finset.range t, γ i
    let Y := smul sk G
    let Γ := ∑ i ∈ Finset.range t, smul (γ i) G
    let δ_i := fun i => (∑ j ∈ Finset.range t, α i j) + (∑ j ∈ Finset.range t, β j i)
    let σ_i := fun i => (∑ j ∈ Finset.range t, μ i j) + (∑ j ∈ Finset.range t, ν j i)
    let δ := ∑ i ∈ Finset.range t, δ_i i
    let σ := ∑ i ∈ Finset.range t, σ_i i
    let R := smul δ_inv Γ
    let s_i := fun i => m * k i + r * σ_i i
    let s := ∑ i ∈ Finset.range t, s_i i
    δ = k_tot * γ_tot ∧
    σ = k_tot * sk ∧
    s = k_tot * (m + r * sk) ∧
    (δ * δ_inv = 1 →
      smul k_tot R = G ∧
      smul s R = smul m G + smul r Y ∧
      (s * s_inv = 1 → smul (s_inv * m) G + smul (s_inv * r) Y = R)) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (c : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (c i) P) = smul (∑ i ∈ Finset.range M, c i) P := by
    intro M c P
    induction M with
    | zero => simp [hzeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsum_comm : ∀ (A B : ℕ) (f : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j := by
    intro A B f
    induction A with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hmta_agg : ∀ (u v : ℕ → F) (p q : ℕ → ℕ → F),
      (∀ i, i < t → ∀ j, j < t → p i j + q i j = u i * v j) →
      (∑ i ∈ Finset.range t, ((∑ j ∈ Finset.range t, p i j) + (∑ j ∈ Finset.range t, q j i))) =
      (∑ i ∈ Finset.range t, u i) * (∑ j ∈ Finset.range t, v j) := by
    intro u v p q hpq
    rw [Finset.sum_add_distrib, hsum_comm t t (fun i j => q j i), ← Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range t, ((∑ j ∈ Finset.range t, p i j) + (∑ j ∈ Finset.range t, q i j))) =
        ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, u i * v j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => hpq i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  intro sk k_tot γ_tot Y Γ δ_i σ_i δ σ R s_i s
  have hδ : δ = k_tot * γ_tot := hmta_agg k γ α β hmta_γ
  have hσ : σ = k_tot * sk := hmta_agg k x μ ν hmta_x
  have hs : s = k_tot * (m + r * sk) := by
    dsimp only [s, s_i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change m * k_tot + r * σ = k_tot * (m + r * sk)
    rw [hσ]; ring
  refine ⟨hδ, hσ, hs, ?_⟩
  intro hδinv
  have hΓ : Γ = smul γ_tot G := hsumL t γ G
  have hR : R = smul (δ_inv * γ_tot) G := by
    dsimp only [R]; rw [hΓ, ← hmul]
  have hkR : smul k_tot R = G := by
    rw [hR, ← hmul]
    have hsc : k_tot * (δ_inv * γ_tot) = 1 := by
      calc k_tot * (δ_inv * γ_tot) = (k_tot * γ_tot) * δ_inv := by ring
        _ = δ * δ_inv := by rw [← hδ]
        _ = 1 := hδinv
    rw [hsc, hone]
  have hsR : smul s R = smul m G + smul r Y := by
    have hs' : s = (m + r * sk) * k_tot := by rw [hs]; ring
    rw [hs', hmul, hkR]
    dsimp only [Y]
    rw [haddL, hmul]
  refine ⟨hkR, hsR, ?_⟩
  intro hsinv
  dsimp only [Y]
  rw [← hmul, ← haddL, hR]
  have hsc : s_inv * m + s_inv * r * sk = δ_inv * γ_tot := by
    calc s_inv * m + s_inv * r * sk
        = s_inv * (m + r * sk) * (δ * δ_inv) := by rw [hδinv, mul_one]; ring
      _ = (s * s_inv) * (δ_inv * γ_tot) := by rw [hδ, hs]; ring
      _ = δ_inv * γ_tot := by rw [hsinv, one_mul]
  rw [hsc]

end B87G_2
