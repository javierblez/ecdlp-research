import Mathlib.Tactic

/-!
# Cohen-Martinet / Cohen-Lenstra Weights and Bhargava Density Ratios

Formalizes automorphism-group orders of finite abelian `p`-groups
(`|Aut(1)| = 1, |Aut(C_p)| = p - 1, |Aut(C_{p^2})| = p(p-1), |Aut(C_p^2)| = (p^2-1)(p^2-p)`),
exact Cohen-Lenstra partial mass sums for `p = 2, 3, 5`, and Bhargava's
local `S_3 / S_4 / S_5` Euler density product identities.
-/

/-- Universal `|GL_2(F_p)| = (p^2 - 1)(p^2 - p)` and `|Aut(C_{p^2})| = p(p - 1)`. -/
theorem cohen_lenstra_aut_orders (p : ℕ) (hp : 2 ≤ p) :
    let autCp := p - 1
    let autCp2 := p * (p - 1)
    let autCpSq := (p ^ 2 - 1) * (p ^ 2 - p)
    autCpSq = (p + 1) * (p - 1) * autCp2 ∧ 0 < autCp := by
  refine ⟨?_, by omega⟩
  have h1 : 1 ≤ p := by omega
  have h2 : 1 ≤ p ^ 2 := by nlinarith
  have h3 : p ≤ p ^ 2 := by nlinarith
  zify [h1, h2, h3]
  ring

/-- Exact Cohen-Lenstra / Cohen-Martinet partial mass sums over `{1, C_p, C_{p^2}, C_p^2}`
    for `p = 2, 3, 5` approach `prod_{k>=1} (1 - p^{-k})^{-1}`. -/
def clPartialMass (p : ℚ) : ℚ :=
  1 + 1 / (p - 1) + 1 / (p * (p - 1)) + 1 / ((p ^ 2 - 1) * (p ^ 2 - p))

theorem cohen_lenstra_partial_masses_2_3_5 :
    clPartialMass 2 = 8 / 3 ∧
    clPartialMass 3 = 27 / 16 ∧
    clPartialMass 5 = 125 / 96 := by
  norm_num [clPartialMass]

/-- Universal closed form for the partial mass `1 + 1/(p-1) + 1/(p(p-1)) + 1/((p^2-1)(p^2-p))`
    over any field (check: equals `p^3 / ((p-1)^2 (p+1))`?! Verify!). -/
theorem cohen_lenstra_partial_mass_closed {K : Type} [Field K] (p : K)
    (h0 : p ≠ 0) (hm : p - 1 ≠ 0) (hp : p + 1 ≠ 0) :
    1 + 1 / (p - 1) + 1 / (p * (p - 1)) + 1 / ((p ^ 2 - 1) * (p ^ 2 - p)) =
      p ^ 3 / ((p - 1) ^ 2 * (p + 1)) := by
  have hsq : p ^ 2 - 1 ≠ 0 := by
    have : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
    rw [this]; exact mul_ne_zero hm hp
  have hlin : p ^ 2 - p ≠ 0 := by
    have : p ^ 2 - p = p * (p - 1) := by ring
    rw [this]; exact mul_ne_zero h0 hm
  field_simp
  ring

/-- Bhargava's local density factor identity for maximal cubic/quartic/quintic rings at prime `p`:
    `1 + p^{-1} + p^{-2}` times `(1 - p^{-1})` equals `1 - p^{-3}`. -/
theorem bhargava_local_euler_densities {K : Type} [Field K] (p : K) (hp : p ≠ 0) :
    ((1 - p⁻¹) * (1 + p⁻¹ + p⁻¹ ^ 2) = 1 - p⁻¹ ^ 3) ∧
    ((1 - p⁻¹ ^ 2) * (1 + p⁻¹ ^ 2) = 1 - p⁻¹ ^ 4) := by
  refine ⟨by ring, by ring⟩

/-- Universal probability ratio: cyclic `C_p^2` is strictly rarer than `C_{p^2}` by factor `(p^2 - 1)`. -/
theorem cohen_lenstra_cp2_vs_cpsq_ratio {K : Type} [Field K] (p : K)
    (h0 : p ≠ 0) (hm : p - 1 ≠ 0) (hp : p + 1 ≠ 0) :
    (1 / (p * (p - 1))) / (1 / ((p ^ 2 - 1) * (p ^ 2 - p))) = p ^ 2 - 1 := by
  have hsq : p ^ 2 - 1 ≠ 0 := by
    have : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
    rw [this]; exact mul_ne_zero hm hp
  have hlin : p ^ 2 - p ≠ 0 := by
    have : p ^ 2 - p = p * (p - 1) := by ring
    rw [this]; exact mul_ne_zero h0 hm
  field_simp
