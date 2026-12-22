import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B127G_2

/-- `BCKL08` (CRYPTO 2008) / `AFGHO` Delegatable Anonymous Credential Chains:
    Level-`k` Issuing Completeness, Unlinkable Projective Re-Randomization & Weighted Aggregation Theorem. -/
theorem bckl08_delegatable_credential_chains
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (x m r r_inv : F) (G1_g : G1) (G2_g : G2),
      r * r_inv = 1 →
      e (smul1 (r * x * m) G1_g) (smul2 r_inv G2_g) = e (smul1 m G1_g) (smul2 x G2_g)) ∧
    (∀ (d : ℕ) (Z M : ℕ → G1) (R pk : ℕ → G2) (μ t t_inv : ℕ → F),
      (∀ k < d, e (Z k) (R k) = e (M k) (pk k)) →
      (∀ k < d, t k * t_inv k = 1) →
      ∀ k < d,
        e (smul1 (μ k * t k) (Z k)) (smul2 (t_inv k) (R k)) =
          e (smul1 (μ k) (M k)) (pk k)) ∧
    (∀ (d : ℕ) (Z M : ℕ → G1) (R pk : ℕ → G2) (μ t t_inv w : ℕ → F),
      (∀ k < d, e (Z k) (R k) = e (M k) (pk k)) →
      (∀ k < d, t k * t_inv k = 1) →
      (∑ k ∈ Finset.range d, smulT (w k) (e (smul1 (μ k * t k) (Z k)) (smul2 (t_inv k) (R k)))) =
        ∑ k ∈ Finset.range d, smulT (w k) (e (smul1 (μ k) (M k)) (pk k))) := by
  have hrerand : ∀ (Z M : G1) (R pk : G2) (μ t t_inv : F),
      e Z R = e M pk → t * t_inv = 1 →
      e (smul1 (μ * t) Z) (smul2 t_inv R) = e (smul1 μ M) pk := by
    intro Z M R pk μ t t_inv hver ht
    rw [he_smulL, he_smulR, he_smulL, ← hT_mul, hver]
    have hsc : μ * t * t_inv = μ := by
      calc μ * t * t_inv = μ * (t * t_inv) := by ring
        _ = μ * 1 := by rw [ht]
        _ = μ := by ring
    rw [hsc]
  refine ⟨?_, ?_, ?_⟩
  · intro x m r r_inv G1_g G2_g hr
    rw [he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul]
    congr 1
    calc r * x * m * r_inv = (r * r_inv) * (m * x) := by ring
      _ = 1 * (m * x) := by rw [hr]
      _ = m * x := by ring
  · intro d Z M R pk μ t t_inv hver ht k hk
    exact hrerand (Z k) (M k) (R k) (pk k) (μ k) (t k) (t_inv k) (hver k hk) (ht k hk)
  · intro d Z M R pk μ t t_inv w hver ht
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt := Finset.mem_range.mp hk
    rw [hrerand (Z k) (M k) (R k) (pk k) (μ k) (t k) (t_inv k) (hver k hlt) (ht k hlt)]

end B127G_2
