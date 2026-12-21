import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B20F_2

/-- Galbraith-Lin-Scott (Eurocrypt 2009) 4-Dimensional `G_2` Frobenius Scalar Multiplication Theorem
    in ANY `AddCommGroup G`: whenever `ψ(Q) = u • Q` (true for ALL `Q ∈ G_2` on `BLS12-381`/`BLS12-377`),
    `(k0 + k1*u + k2*u^2 + k3*u^3) • Q = k0 • Q + k1 • ψ(Q) + k2 • ψ^[2](Q) + k3 • ψ^[3](Q)`. -/
theorem gls_4d_g2_scalar_eval {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) (k0 k1 k2 k3 : ℤ) :
    (k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3) • Q =
      k0 • Q + k1 • ψ Q + k2 • ψ^[2] Q + k3 • ψ^[3] Q := by
  have hψ2 : ψ^[2] Q = (u ^ 2) • Q := by
    change ψ (ψ Q) = (u ^ 2) • Q
    rw [hψ, map_zsmul, hψ, ← mul_zsmul, sq]
  have hψ3 : ψ^[3] Q = (u ^ 3) • Q := by
    change ψ (ψ^[2] Q) = (u ^ 3) • Q
    rw [hψ2, map_zsmul, hψ, ← mul_zsmul]
    congr 1; ring
  rw [hψ, hψ2, hψ3, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      add_zsmul, add_zsmul, add_zsmul]

/-- Exact 4-limb quarter-width radix-`u` decomposition over `ℤ`: for ANY `u ≥ 2` and ANY scalar
    `0 ≤ k < u^4 - u^2 + 1` (the `BLS12` subgroup order `r`), iterated Euclidean division yields
    four limbs `k0, k1, k2, k3 ∈ [0, u)` satisfying `k = k0 + k1*u + k2*u^2 + k3*u^3` identically! -/
theorem bls12_4limb_quarter_width_split (u k : ℤ) (hu : 2 ≤ u)
    (hk0 : 0 ≤ k) (hkr : k < u ^ 4 - u ^ 2 + 1) :
    let k0 := k % u
    let q1 := k / u
    let k1 := q1 % u
    let q2 := q1 / u
    let k2 := q2 % u
    let k3 := q2 / u
    (k = k0 + k1 * u + k2 * u ^ 2 + k3 * u ^ 3) ∧
    (0 ≤ k0 ∧ k0 < u) ∧ (0 ≤ k1 ∧ k1 < u) ∧ (0 ≤ k2 ∧ k2 < u) ∧ (0 ≤ k3 ∧ k3 < u) := by
  dsimp only
  have hu0 : 0 < u := by linarith
  have hune : u ≠ 0 := ne_of_gt hu0
  set q1 := k / u
  set q2 := q1 / u
  set k3 := q2 / u
  have hd0 : u * q1 + k % u = k := Int.mul_ediv_add_emod k u
  have hd1 : u * q2 + q1 % u = q1 := Int.mul_ediv_add_emod q1 u
  have hd2 : u * k3 + q2 % u = q2 := Int.mul_ediv_add_emod q2 u
  have hrecon : k = k % u + (q1 % u) * u + (q2 % u) * u ^ 2 + k3 * u ^ 3 := by
    have h0 : u * q1 + k % u - k = 0 := sub_eq_zero.mpr hd0
    have h1 : u * q2 + q1 % u - q1 = 0 := sub_eq_zero.mpr hd1
    have h2 : u * k3 + q2 % u - q2 = 0 := sub_eq_zero.mpr hd2
    calc k = k + (u * q1 + k % u - k) + u * (u * q2 + q1 % u - q1) + u ^ 2 * (u * k3 + q2 % u - q2) := by
            rw [h0, h1, h2]; ring
      _ = k % u + (q1 % u) * u + (q2 % u) * u ^ 2 + k3 * u ^ 3 := by ring
  have hk0_nn : 0 ≤ k % u := Int.emod_nonneg k hune
  have hk0_lt : k % u < u := Int.emod_lt_of_pos k hu0
  have hq1_nn : 0 ≤ q1 := Int.ediv_nonneg hk0 (le_of_lt hu0)
  have hk1_nn : 0 ≤ q1 % u := Int.emod_nonneg q1 hune
  have hk1_lt : q1 % u < u := Int.emod_lt_of_pos q1 hu0
  have hq2_nn : 0 ≤ q2 := Int.ediv_nonneg hq1_nn (le_of_lt hu0)
  have hk2_nn : 0 ≤ q2 % u := Int.emod_nonneg q2 hune
  have hk2_lt : q2 % u < u := Int.emod_lt_of_pos q2 hu0
  have hk3_nn : 0 ≤ k3 := Int.ediv_nonneg hq2_nn (le_of_lt hu0)
  have hk3_lt : k3 < u := by
    by_contra hlt
    have hge : u ≤ k3 := le_of_not_gt hlt
    have hu3 : 0 < u ^ 3 := by positivity
    have hmul : u * u ^ 3 ≤ k3 * u ^ 3 := by nlinarith
    have hrem_nn : 0 ≤ k % u + (q1 % u) * u + (q2 % u) * u ^ 2 := by
      have h1 : 0 ≤ (q1 % u) * u := mul_nonneg hk1_nn (le_of_lt hu0)
      have h2 : 0 ≤ (q2 % u) * u ^ 2 := mul_nonneg hk2_nn (sq_nonneg u)
      linarith
    have hu4 : u * u ^ 3 = u ^ 4 := by ring
    have hu2 : 4 ≤ u ^ 2 := by nlinarith
    linarith
  exact ⟨hrecon, ⟨hk0_nn, hk0_lt⟩, ⟨hk1_nn, hk1_lt⟩, ⟨hk2_nn, hk2_lt⟩, ⟨hk3_nn, hk3_lt⟩⟩

end B20F_2
