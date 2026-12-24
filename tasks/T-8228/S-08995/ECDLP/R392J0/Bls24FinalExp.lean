import Mathlib.Tactic

namespace ECDLP.R392J0

/--
Main theorem `ECDLP.R392J0.H3`: BLS24 `Φ_24(p)` divisibility, easy-part factorization,
and `p^12 + 1` factorization over `ℤ`.
For `r = z^8 - z^4 + 1` and `p = z + q * r`, proves:
1. `r ∣ (p^8 - p^4 + 1)`,
2. `p^24 - 1 = (p^12 - 1) * (p^4 + 1) * (p^8 - p^4 + 1)`,
3. `p^12 + 1 = (p^4 + 1) * (p^8 - p^4 + 1)`.
-/
theorem H3 (z q : ℤ) :
    let r : ℤ := z ^ 8 - z ^ 4 + 1
    let p : ℤ := z + q * r
    r ∣ (p ^ 8 - p ^ 4 + 1) ∧
    p ^ 24 - 1 = (p ^ 12 - 1) * (p ^ 4 + 1) * (p ^ 8 - p ^ 4 + 1) ∧
    p ^ 12 + 1 = (p ^ 4 + 1) * (p ^ 8 - p ^ 4 + 1) := by
  intro r p
  refine ⟨?_, ?_, ?_⟩
  · have hmod : p ≡ z [ZMOD r] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      dsimp only [p]
      ring
    have h8 : p ^ 8 ≡ z ^ 8 [ZMOD r] := hmod.pow 8
    have h4 : p ^ 4 ≡ z ^ 4 [ZMOD r] := hmod.pow 4
    have hdiff : p ^ 8 - p ^ 4 + 1 ≡ z ^ 8 - z ^ 4 + 1 [ZMOD r] :=
      (h8.sub h4).add (Int.ModEq.refl 1)
    have hzero : z ^ 8 - z ^ 4 + 1 ≡ 0 [ZMOD r] := by
      rw [Int.modEq_zero_iff_dvd]
    exact Int.modEq_zero_iff_dvd.mp (hdiff.trans hzero)
  · generalize p = a
    ring
  · generalize p = a
    ring

/--
Exact `p^12`-Frobenius inversion on the cyclotomic subgroup `G_{Φ_24}`:
in any `CommGroup G`, if `g ^ (p^8 - p^4 + 1) = 1`, then `g ^ (p^12) = g⁻¹`,
enabling inversion-free conjugation during BLS24 final exponentiation.
-/
theorem bls24_frobenius12_inversion {G : Type*} [CommGroup G] (g : G) (p : ℤ)
    (hcyc : g ^ (p ^ 8 - p ^ 4 + 1) = 1) :
    g ^ (p ^ 12) = g⁻¹ := by
  have hfac : p ^ 12 + 1 = (p ^ 8 - p ^ 4 + 1) * (p ^ 4 + 1) := by ring
  have hmul : g ^ (p ^ 12) * g = 1 := by
    calc
      g ^ (p ^ 12) * g = g ^ (p ^ 12) * g ^ (1 : ℤ) := by rw [zpow_one]
      _ = g ^ (p ^ 12 + 1) := (zpow_add g (p ^ 12) 1).symm
      _ = g ^ ((p ^ 8 - p ^ 4 + 1) * (p ^ 4 + 1)) := by rw [hfac]
      _ = (g ^ (p ^ 8 - p ^ 4 + 1)) ^ (p ^ 4 + 1) := zpow_mul g _ _
      _ = (1 : G) ^ (p ^ 4 + 1) := by rw [hcyc]
      _ = 1 := one_zpow _
  exact eq_inv_of_mul_eq_one_left hmul

/--
Modular embedding-degree and Frobenius-negation corollaries of `H3`:
for `r = z^8 - z^4 + 1` and `p = z + q * r`, proves
`r ∣ (p^12 + 1)`, `p^12 ≡ -1 [ZMOD r]`, and `r ∣ (p^24 - 1)`.
-/
theorem bls24_embedding_corollaries (z q : ℤ) :
    let r : ℤ := z ^ 8 - z ^ 4 + 1
    let p : ℤ := z + q * r
    r ∣ (p ^ 12 + 1) ∧
    p ^ 12 ≡ -1 [ZMOD r] ∧
    r ∣ (p ^ 24 - 1) := by
  intro r p
  obtain ⟨hphi, heasy, h12⟩ := H3 z q
  have hr12 : r ∣ (p ^ 12 + 1) := by
    rw [h12]
    exact dvd_mul_of_dvd_right hphi _
  have hneg : p ^ 12 ≡ -1 [ZMOD r] := by
    rw [Int.modEq_iff_dvd]
    have : (-1 : ℤ) - p ^ 12 = -(p ^ 12 + 1) := by ring
    rw [this]
    exact dvd_neg.mpr hr12
  have hr24 : r ∣ (p ^ 24 - 1) := by
    rw [heasy]
    exact dvd_mul_of_dvd_right hphi _
  exact ⟨hr12, hneg, hr24⟩

end ECDLP.R392J0
