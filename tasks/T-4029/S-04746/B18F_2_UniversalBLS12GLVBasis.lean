import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B18F_2

/-- Universal `BLS12` `G_1` GLV short lattice basis over ANY `CommRing R`:
    for `r = u^4 - u^2 + 1` and `λ = -u^2`, the pair `v1 = (u^2, 1)`, `v2 = (1, 1 - u^2)`
    generates the exact GLV kernel lattice with `det(v1, v2) = -r`. -/
theorem universal_bls12_glv_short_basis {R : Type*} [CommRing R] (u : R) :
    let r := u ^ 4 - u ^ 2 + 1
    let lam := -u ^ 2
    let v1x := u ^ 2; let v1y := (1 : R)
    let v2x := (1 : R); let v2y := 1 - u ^ 2
    (v1x + v1y * lam = 0) ∧
    (v2x + v2y * lam = r) ∧
    (v1x * v2y - v1y * v2x = -r) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Exact zero-error single-division `BLS12` `G_1` GLV scalar decomposition over `ℤ`:
    for ANY `|u| ≥ 2` (so `u^2 ≥ 4`) and ANY scalar `0 ≤ k < r = u^4 - u^2 + 1`,
    setting `k1 = k % u^2` and `k2 = -(k / u^2)` gives:
    1. `k = k1 + k2 * (-u^2)` EXACTLY over `ℤ` (hence `k • P = k1 • P + k2 • φ(P)` for `φ(P) = (-u^2) • P`!),
    2. `0 ≤ k1 < u^2` AND `0 ≤ -k2 < u^2` (strict half-width 128-bit scalars on BLS12-381 & BLS12-377!). -/
theorem bls12_exact_glv_scalar_split (u k : ℤ) (hu : 2 ≤ u ^ 2)
    (hk0 : 0 ≤ k) (hkr : k < u ^ 4 - u ^ 2 + 1) :
    let k1 := k % u ^ 2
    let k2 := -(k / u ^ 2)
    (k = k1 + k2 * (-u ^ 2)) ∧
    (0 ≤ k1 ∧ k1 < u ^ 2) ∧
    (0 ≤ -k2 ∧ -k2 < u ^ 2) := by
  dsimp only
  have hu0 : 0 < u ^ 2 := by linarith
  have hdiv : u ^ 2 * (k / u ^ 2) + k % u ^ 2 = k := Int.mul_ediv_add_emod k (u ^ 2)
  have hmod0 : 0 ≤ k % u ^ 2 := Int.emod_nonneg k (ne_of_gt hu0)
  have hmodu : k % u ^ 2 < u ^ 2 := Int.emod_lt_of_pos k hu0
  have hq0 : 0 ≤ k / u ^ 2 := Int.ediv_nonneg hk0 (le_of_lt hu0)
  have hqu : k / u ^ 2 < u ^ 2 := by
    by_contra hge
    push_neg at hge
    have hmul : u ^ 2 * u ^ 2 ≤ u ^ 2 * (k / u ^ 2) := by nlinarith
    have h4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    linarith
  refine ⟨by linarith, ⟨hmod0, hmodu⟩, ⟨by linarith, by linarith⟩⟩

end B18F_2
