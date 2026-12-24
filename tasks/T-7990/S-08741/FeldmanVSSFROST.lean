import Mathlib

/-!
# T-7990: Feldman VSS Share Verification, Tamper Detection, and FROST Blame Localization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) over any
`[AddCommGroup G]` covering:
1. `feldman_vss_completeness` & `feldman_vss_deg2_completeness`:
   honest Feldman VSS share `s = ∑ j, a_j * x^j` satisfies `s • G = ∑ j, (x^j) • C_j`
   where `C_j = a_j • G`.
2. `feldman_vss_tamper_detection`: in an exact order-`r` group, any tampered share
   `s' = s + δ` with `¬ r ∣ δ` strictly fails Feldman commitment verification.
3. `feldman_public_share_lagrange_group`: group-level Lagrange recombination of Feldman
   public shares `∑ i, λ_i • Y_i = C_0` whenever `r ∣ ((∑ i, λ_i * s_i) - a_0)`.
4. `frost_cheater_identification` & `frost_unique_blame_localization`:
   if signer `i0` submits a corrupted partial signature `z_{i0} + δ` with `¬ r ∣ δ`, then
   (a) the aggregate FROST signature strictly fails standard Schnorr verification, and
   (b) for every signer `j` in the quorum, `z_j • G ≠ R_j + (c * λ_j) • Y_j ↔ j = i0`,
   uniquely localizing the cheater.
-/

namespace FeldmanVSSFROST

section FeldmanVSS

variable {G : Type*} [AddCommGroup G]

/-- **Arbitrary-threshold Feldman VSS completeness**: for polynomial coefficients
`a : Fin t → ℤ`, commitments `C j = a j • G_gen`, and share `s = ∑ j, a j * x^j`,
`s • G_gen = ∑ j, (x^j) • C j`. -/
theorem feldman_vss_completeness {t : ℕ} (G_gen : G) (a : Fin t → ℤ) (x : ℤ) :
    let C : Fin t → G := fun j => a j • G_gen
    let s : ℤ := ∑ j : Fin t, a j * x ^ (j : ℕ)
    s • G_gen = ∑ j : Fin t, (x ^ (j : ℕ)) • C j := by
  dsimp only
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, mul_comm]

/-- **Degree-2 (`3`-of-`5`) Feldman VSS completeness**:
`(a0 + a1*x + a2*x^2) • G = C0 + x • C1 + x^2 • C2`. -/
theorem feldman_vss_deg2_completeness (G_gen : G) (a0 a1 a2 x : ℤ) :
    let C0 := a0 • G_gen
    let C1 := a1 • G_gen
    let C2 := a2 • G_gen
    (a0 + a1 * x + a2 * x ^ 2) • G_gen = C0 + x • C1 + (x ^ 2) • C2 := by
  dsimp only
  rw [add_smul, add_smul, smul_smul, smul_smul, mul_comm a1 x, mul_comm a2 (x ^ 2)]

/-- **Feldman VSS tamper detection**: in an exact order-`r` group (`m • G = 0 ↔ r ∣ m`),
any tampered share `s' = s + δ` with `¬ r ∣ δ` strictly fails Feldman commitment verification. -/
theorem feldman_vss_tamper_detection {t : ℕ} (G_gen : G) (r : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (a : Fin t → ℤ) (x δ : ℤ) (hndiv : ¬ r ∣ δ) :
    let C : Fin t → G := fun j => a j • G_gen
    let s : ℤ := ∑ j : Fin t, a j * x ^ (j : ℕ)
    (s + δ) • G_gen ≠ ∑ j : Fin t, (x ^ (j : ℕ)) • C j := by
  dsimp only
  intro heq
  have hhon := feldman_vss_completeness G_gen a x
  dsimp only at hhon
  rw [← hhon, add_smul] at heq
  have hzero : δ • G_gen = 0 := by
    have hsub := congrArg (fun P => P - (∑ j : Fin t, a j * x ^ (j : ℕ)) • G_gen) heq
    simpa using hsub
  exact hndiv ((hord δ).mp hzero)

/-- **Group-level Lagrange recombination of public shares**: if `r • G_gen = 0` and
`r ∣ ((∑ i, lam i * s i) - a0)`, then `∑ i, lam i • (s i • G_gen) = a0 • G_gen`. -/
theorem feldman_public_share_lagrange_group {t : ℕ} (G_gen : G) (r a0 : ℤ)
    (lam s : Fin t → ℤ)
    (hrG : r • G_gen = 0)
    (hlag : r ∣ ((∑ i : Fin t, lam i * s i) - a0)) :
    (∑ i : Fin t, lam i • (s i • G_gen)) = a0 • G_gen := by
  have hsum : (∑ i : Fin t, lam i • (s i • G_gen)) = (∑ i : Fin t, lam i * s i) • G_gen := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
  rw [hsum]
  rcases hlag with ⟨q, hq⟩
  have heq : (∑ i : Fin t, lam i * s i) = a0 + q * r := by linear_combination hq
  rw [heq, add_smul, mul_smul, hrG, smul_zero, add_zero]

end FeldmanVSS

section FROSTBlame

variable {G : Type*} [AddCommGroup G]

/-- **FROST cheater identification & aggregate failure**: in an exact order-`r` group,
if signer `i0` corrupts their honest partial signature `z_i0` by `δ` (`¬ r ∣ δ`), then
BOTH the individual partial-signature check for `i0` fails AND the aggregate FROST
signature `z_agg + δ` fails standard Schnorr verification. -/
theorem frost_cheater_identification (G_gen R_i Y_i R_agg Y : G)
    (r c lam_i z_i z_agg δ : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (hhon_i : z_i • G_gen = R_i + (c * lam_i) • Y_i)
    (hhon_agg : z_agg • G_gen = R_agg + c • Y)
    (hndiv : ¬ r ∣ δ) :
    (z_i + δ) • G_gen ≠ R_i + (c * lam_i) • Y_i ∧
    (z_agg + δ) • G_gen ≠ R_agg + c • Y := by
  constructor
  · intro heq
    rw [add_smul, hhon_i] at heq
    have hzero : δ • G_gen = 0 := by
      have hsub := congrArg (fun P => P - (R_i + (c * lam_i) • Y_i)) heq
      simpa using hsub
    exact hndiv ((hord δ).mp hzero)
  · intro heq
    rw [add_smul, hhon_agg] at heq
    have hzero : δ • G_gen = 0 := by
      have hsub := congrArg (fun P => P - (R_agg + c • Y)) heq
      simpa using hsub
    exact hndiv ((hord δ).mp hzero)

/-- **Exact `iff` FROST blame localization**: if every signer `j ≠ i0` submits an honest
partial signature (`z j • G = R j + (c * lam j) • Y j`), while signer `i0` adds nonzero
corruption `δ` (`¬ r ∣ δ`), then for EVERY signer `j : Fin t`, partial verification fails
if and only if `j = i0`. -/
theorem frost_unique_blame_localization {t : ℕ} (G_gen : G) (r c : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (R_pt Y_pt : Fin t → G) (lam z_hon z_sub : Fin t → ℤ)
    (i0 : Fin t) (δ : ℤ)
    (hhon : ∀ j : Fin t, z_hon j • G_gen = R_pt j + (c * lam j) • Y_pt j)
    (hsub_hon : ∀ j : Fin t, j ≠ i0 → z_sub j = z_hon j)
    (hsub_bad : z_sub i0 = z_hon i0 + δ)
    (hndiv : ¬ r ∣ δ) :
    ∀ j : Fin t, z_sub j • G_gen ≠ R_pt j + (c * lam j) • Y_pt j ↔ j = i0 := by
  intro j
  constructor
  · intro hne
    by_contra hji
    apply hne
    rw [hsub_hon j hji]
    exact hhon j
  · rintro rfl
    rw [hsub_bad]
    intro heq
    rw [add_smul, hhon j] at heq
    have hzero : δ • G_gen = 0 := by
      have hsub := congrArg (fun P => P - (R_pt j + (c * lam j) • Y_pt j)) heq
      simpa using hsub
    exact hndiv ((hord δ).mp hzero)

end FROSTBlame

end FeldmanVSSFROST
