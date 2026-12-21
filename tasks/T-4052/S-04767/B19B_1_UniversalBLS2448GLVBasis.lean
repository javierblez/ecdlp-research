import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B19B_1

/-- Universal cyclotomic `BLS` (`BLS24` at `M = u^4`, `BLS48` at `M = u^8`) `G_1` GLV short lattice
    basis over ANY `CommRing R`: for `r = M^2 - M + 1` and `λ = -M`, `v1 = (M, 1)` and `v2 = (1, 1 - M)`
    generate the exact GLV kernel lattice with `det(v1, v2) = -r`. -/
theorem universal_bls_cyclotomic_glv_basis {R : Type*} [CommRing R] (M : R) :
    let r := M ^ 2 - M + 1
    let lam := -M
    (M + 1 * lam = 0) ∧
    (1 + (1 - M) * lam = r) ∧
    (M * (1 - M) - 1 * 1 = -r) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Exact zero-error single-division half-width GLV scalar splitting over `ℤ` for ANY `M ≥ 2`
    (instantiated immediately to `BLS24` at `M = u^4` and `BLS48` at `M = u^8`):
    for EVERY `0 ≤ k < M^2 - M + 1`, `k = (k % M) + (-(k / M)) * (-M)` with `0 ≤ k1 < M` and `0 ≤ -k2 < M`. -/
theorem bls_cyclotomic_exact_glv_split (M k : ℤ) (hM : 2 ≤ M)
    (hk0 : 0 ≤ k) (hkr : k < M ^ 2 - M + 1) :
    let k1 := k % M
    let k2 := -(k / M)
    (k = k1 + k2 * (-M)) ∧
    (0 ≤ k1 ∧ k1 < M) ∧
    (0 ≤ -k2 ∧ -k2 < M) := by
  dsimp only
  have hM0 : 0 < M := by linarith
  have hdiv : M * (k / M) + k % M = k := Int.mul_ediv_add_emod k M
  have hmod0 : 0 ≤ k % M := Int.emod_nonneg k (ne_of_gt hM0)
  have hmodM : k % M < M := Int.emod_lt_of_pos k hM0
  have hq0 : 0 ≤ k / M := Int.ediv_nonneg hk0 (le_of_lt hM0)
  have hqM : k / M < M := by
    by_contra hge
    push_neg at hge
    have hmul : M * M ≤ M * (k / M) := by nlinarith
    have hsq : M ^ 2 = M * M := by ring
    linarith
  refine ⟨by linarith, ⟨hmod0, hmodM⟩, ⟨by linarith, by linarith⟩⟩

/-- Explicit instantiations for `BLS24` (`M = u^4`, `r = u^8 - u^4 + 1`) and `BLS48`
    (`M = u^8`, `r = u^16 - u^8 + 1`) over any `CommRing R`. -/
theorem bls24_and_bls48_glv_bases {R : Type*} [CommRing R] (u : R) :
    ((u ^ 4 + 1 * (-u ^ 4) = 0) ∧ (1 + (1 - u ^ 4) * (-u ^ 4) = u ^ 8 - u ^ 4 + 1) ∧
      (u ^ 4 * (1 - u ^ 4) - 1 = -(u ^ 8 - u ^ 4 + 1))) ∧
    ((u ^ 8 + 1 * (-u ^ 8) = 0) ∧ (1 + (1 - u ^ 8) * (-u ^ 8) = u ^ 16 - u ^ 8 + 1) ∧
      (u ^ 8 * (1 - u ^ 8) - 1 = -(u ^ 16 - u ^ 8 + 1))) := by
  exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

end B19B_1
