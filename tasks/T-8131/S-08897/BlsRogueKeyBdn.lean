import Mathlib.Tactic

/-!
# T-8131: BLS aggregate signature completeness, rogue-key cancellation, and BDN delinearization

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R385J0` proving:
1. `ECDLP.R385J0.H3`:
   - same-message BLS aggregate completeness: `x1 * h + x2' * h = (x1 + x2') * h`,
   - rogue-key cancellation: `x1 + (x2' - x1) = x2'`,
   - BDN delinearization identity: `t1 * x1 + t2 * (x2' - x1) - t2 * x2' = (t1 - t2) * x1`,
   - non-cancellation modulo prime `r`: whenever `Prime r`, `¬ (r ∣ x1)`, and `¬ (r ∣ (t1 - t2))`,
     `¬ (r ∣ (t1 * x1 + t2 * (x2' - x1) - t2 * x2'))`.
2. `ECDLP.R385J0.bls_naive_rogue_key_forgery`: in any bilinear pairing setting
   `e : G1 → G2 → GT`, registering `pk2_rogue = x2' • G2 - pk1` allows an attacker
   without `x1` to forge `σ_rogue = x2' • H` passing `e σ_rogue G2 = e H (pk1 + pk2_rogue)`.
3. `ECDLP.R385J0.bls_bdn_completeness_and_defense`: under BDN delinearization
   `apk = t1 • pk1 + t2 • pk2`, honest `σ_bdn = t1 • (x1 • H) + t2 • (x2 • H)` satisfies
   `e σ_bdn G2 = e H apk`, while the rogue-key forgery `σ_att = t2 • (x2' • H)` produces
   exact pairing discrepancy `e H (t1 • pk1 + t2 • pk2_rogue) * (e σ_att G2)⁻¹ = (e H G2) ^ ((t1 - t2) * x1)`
   (nonzero whenever `e H G2` has prime order `r`, `r ∤ x1`, and `r ∤ (t1 - t2)`).
-/

namespace ECDLP.R385J0

/-- **T-8131 target theorem `ECDLP.R385J0.H3`**:
1. Same-message BLS aggregate completeness: `x1 * h + x2' * h = (x1 + x2') * h`,
2. Rogue-key cancellation: `x1 + (x2' - x1) = x2'`,
3. BDN delinearization: `t1 * x1 + t2 * (x2' - x1) - t2 * x2' = (t1 - t2) * x1`,
4. Non-cancellation mod prime `r`: if `Prime r`, `¬ (r ∣ x1)`, and `¬ (r ∣ (t1 - t2))`,
   then `¬ (r ∣ (t1 * x1 + t2 * (x2' - x1) - t2 * x2'))`. -/
theorem H3 (r x1 x2' h t1 t2 : ℤ) :
    x1 * h + x2' * h = (x1 + x2') * h ∧
    x1 + (x2' - x1) = x2' ∧
    t1 * x1 + t2 * (x2' - x1) - t2 * x2' = (t1 - t2) * x1 ∧
    (Prime r → ¬ (r ∣ x1) → ¬ (r ∣ (t1 - t2)) →
      ¬ (r ∣ (t1 * x1 + t2 * (x2' - x1) - t2 * x2'))) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro hr hx1 ht hdvd
  have hrew : t1 * x1 + t2 * (x2' - x1) - t2 * x2' = (t1 - t2) * x1 := by ring
  rw [hrew] at hdvd
  rcases hr.dvd_or_dvd hdvd with h1 | h2
  · exact ht h1
  · exact hx1 h2

/-- Bilinear-pairing formalization of the naive BLS rogue-key forgery:
given honest public key `pk1 = x1 • G2`, an adversary registering `pk2_rogue = x2' • G2 - pk1`
forges `σ_rogue = x2' • H` passing `e σ_rogue G2 = e H (pk1 + pk2_rogue)` without knowing `x1`. -/
theorem bls_naive_rogue_key_forgery
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (hbilin : ∀ (m n : ℤ) (P : G1) (Q : G2), e (m • P) (n • Q) = (e P Q) ^ (m * n))
    (H : G1) (G2_gen : G2) (x1 x2' : ℤ) :
    let pk1 : G2 := x1 • G2_gen
    let pk2_rogue : G2 := x2' • G2_gen - pk1
    let σ_rogue : G1 := x2' • H
    e σ_rogue G2_gen = e H (pk1 + pk2_rogue) := by
  dsimp only
  have hcancel : x1 • G2_gen + (x2' • G2_gen - x1 • G2_gen) = x2' • G2_gen := by abel
  rw [hcancel]
  have hL := hbilin x2' 1 H G2_gen
  have hR := hbilin 1 x2' H G2_gen
  simp only [one_smul, mul_one, one_mul] at hL hR
  rw [hL, hR]

/-- BDN delinearized BLS aggregate completeness and rogue-key defense in a bilinear group:
1. Honest completeness: `e (t1 • (x1 • H) + t2 • (x2 • H)) G2 = e H (t1 • (x1 • G2) + t2 • (x2 • G2))`.
2. Rogue-key discrepancy: for `pk2_rogue = x2' • G2 - x1 • G2` and `σ_att = t2 • (x2' • H)`,
   `e H (t1 • pk1 + t2 • pk2_rogue) * (e σ_att G2)⁻¹ = (e H G2) ^ ((t1 - t2) * x1)`.
3. Rejection under prime order `r`: if `∀ m : ℤ, (e H G2) ^ m = 1 ↔ r ∣ m`, `Prime r`,
   `¬ (r ∣ x1)`, and `¬ (r ∣ (t1 - t2))`, then `e σ_att G2 ≠ e H (t1 • pk1 + t2 • pk2_rogue)`. -/
theorem bls_bdn_completeness_and_defense
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (hbilin : ∀ (m n : ℤ) (P : G1) (Q : G2), e (m • P) (n • Q) = (e P Q) ^ (m * n))
    (H : G1) (G2_gen : G2) (r x1 x2 x2' t1 t2 : ℤ) :
    let pk1 : G2 := x1 • G2_gen
    let pk2 : G2 := x2 • G2_gen
    let pk2_rogue : G2 := x2' • G2_gen - pk1
    let σ_honest : G1 := t1 • (x1 • H) + t2 • (x2 • H)
    let apk_honest : G2 := t1 • pk1 + t2 • pk2
    let σ_att : G1 := t2 • (x2' • H)
    let apk_rogue : G2 := t1 • pk1 + t2 • pk2_rogue
    e σ_honest G2_gen = e H apk_honest ∧
    e H apk_rogue * (e σ_att G2_gen)⁻¹ = (e H G2_gen) ^ ((t1 - t2) * x1) ∧
    ((∀ m : ℤ, (e H G2_gen) ^ m = 1 ↔ r ∣ m) →
      Prime r → ¬ (r ∣ x1) → ¬ (r ∣ (t1 - t2)) →
      e σ_att G2_gen ≠ e H apk_rogue) := by
  dsimp only
  have hσ_hon : t1 • (x1 • H) + t2 • (x2 • H) = (t1 * x1 + t2 * x2) • H := by module
  have hapk_hon : t1 • (x1 • G2_gen) + t2 • (x2 • G2_gen) = (t1 * x1 + t2 * x2) • G2_gen := by module
  have hcomp : e (t1 • (x1 • H) + t2 • (x2 • H)) G2_gen =
      e H (t1 • (x1 • G2_gen) + t2 • (x2 • G2_gen)) := by
    rw [hσ_hon, hapk_hon]
    have hL := hbilin (t1 * x1 + t2 * x2) 1 H G2_gen
    have hR := hbilin 1 (t1 * x1 + t2 * x2) H G2_gen
    simp only [one_smul, mul_one, one_mul] at hL hR
    rw [hL, hR]
  have hapk_rog : t1 • (x1 • G2_gen) + t2 • (x2' • G2_gen - x1 • G2_gen) =
      (t1 * x1 + t2 * (x2' - x1)) • G2_gen := by module
  have hσ_att : t2 • (x2' • H) = (t2 * x2') • H := by module
  have hdisc :
      e H (t1 • (x1 • G2_gen) + t2 • (x2' • G2_gen - x1 • G2_gen)) *
        (e (t2 • (x2' • H)) G2_gen)⁻¹ =
      (e H G2_gen) ^ ((t1 - t2) * x1) := by
    rw [hapk_rog, hσ_att]
    have hL := hbilin 1 (t1 * x1 + t2 * (x2' - x1)) H G2_gen
    have hR := hbilin (t2 * x2') 1 H G2_gen
    simp only [one_smul, mul_one, one_mul] at hL hR
    rw [hL, hR, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  refine ⟨hcomp, hdisc, ?_⟩
  intro hord hr hx1 ht heq
  have h1 : (e H G2_gen) ^ ((t1 - t2) * x1) = 1 := by
    rw [← hdisc, heq, mul_inv_cancel]
  have hdvd : r ∣ ((t1 - t2) * x1) := (hord _).mp h1
  rcases hr.dvd_or_dvd hdvd with h1' | h2'
  · exact ht h1'
  · exact hx1 h2'

end ECDLP.R385J0
