import Mathlib.Tactic

/-!
# T-9765 (R1084 Step 2): Exact Legendre-to-Short-Weierstrass Discriminant Identity

For the Legendre elliptic curve `E_lam : y^2 = x * (x - 1) * (x - lam)` over any field `K`
with `(3 : K) ≠ 0`, the depressing shift `u = x - (lam + 1) / 3` transforms `E_lam` into
short Weierstrass form `y^2 = u^3 + legA(lam) * u + legB(lam)` with:

  `legA lam = (-lam ^ 2 + lam - 1) / 3`
  `legB lam = -((lam + 1) * (2 * lam - 1) * (lam - 2)) / 27`

This file proves `R1084.H2` over any `{K : Type*} [Field K]` with zero `sorry` and zero custom axioms:
  `4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2)`
together with the purely constructive `CommRing` cleared-denominator identity, the exact
nonsingularity equivalence `4a^3 + 27b^2 ≠ 0 ↔ lam ≠ 0 ∧ lam ≠ 1`, `S_3` symmetry properties,
and the classical Legendre `j`-invariant identity.
-/

namespace R1084

section Definitions

variable {K : Type*} [Field K]

/-- Legendre curve predicate `E_lam : y^2 = x * (x - 1) * (x - lam)`. -/
def OnLeg (lam x y : K) : Prop :=
  y ^ 2 = x * (x - 1) * (x - lam)

/-- Short Weierstrass curve predicate `y^2 = u^3 + a*u + b`. -/
def OnSW (a b u y : K) : Prop :=
  y ^ 2 = u ^ 3 + a * u + b

/-- Short Weierstrass `a`-coefficient of the depressed Legendre curve `E_lam`. -/
def legA (lam : K) : K :=
  (-lam ^ 2 + lam - 1) / 3

/-- Short Weierstrass `b`-coefficient of the depressed Legendre curve `E_lam`. -/
def legB (lam : K) : K :=
  -((lam + 1) * (2 * lam - 1) * (lam - 2)) / 27

/-- Shift from Legendre `x` to short Weierstrass `u`. -/
def legToSWX (lam x : K) : K :=
  x - (lam + 1) / 3

/-- Inverse shift from short Weierstrass `u` to Legendre `x`. -/
def swToLegX (lam u : K) : K :=
  u + (lam + 1) / 3

/-- Normalized discriminant `4 * a^3 + 27 * b^2`. -/
def swDisc (a b : K) : K :=
  4 * a ^ 3 + 27 * b ^ 2

/-- R1084 Hypothesis `H2`: exact Legendre-to-short-Weierstrass discriminant identity
over any field `K` with `(3 : K) ≠ 0`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (lam : K), (3 : K) ≠ 0 →
    4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2)

end Definitions

section RingIdentity

/-- Purely constructive cleared-denominator polynomial identity valid in any `CommRing R`
(all characteristics): `4*(-lam^2 + lam - 1)^3 + ((lam+1)*(2*lam-1)*(lam-2))^2 = -(27*lam^2*(lam-1)^2)`. -/
theorem leg_disc_cleared_ring {R : Type*} [CommRing R] (lam : R) :
    4 * (-lam ^ 2 + lam - 1) ^ 3 + ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 =
      -(27 * (lam ^ 2 * (lam - 1) ^ 2)) := by
  ring

/-- Cleared-denominator cubic shift identity valid in any `CommRing R`. -/
theorem leg_shift_cleared_ring {R : Type*} [CommRing R] (lam x : R) :
    27 * (x * (x - 1) * (x - lam)) =
      (3 * x - (lam + 1)) ^ 3 + 3 * (-lam ^ 2 + lam - 1) * (3 * x - (lam + 1)) -
        (lam + 1) * (2 * lam - 1) * (lam - 2) := by
  ring

end RingIdentity

section MainTheorems

variable {K : Type*} [Field K]

/-- Auxiliary non-vanishing of `27` from `(3 : K) ≠ 0`. -/
theorem twentySeven_ne_zero (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  have h27 : (27 : K) = (3 : K) ^ 3 := by norm_num
  rw [h27]
  exact pow_ne_zero 3 h3

/-- **Main Theorem (`R1084.H2`):** For any field `K` with `(3 : K) ≠ 0` and all `lam : K`,
`4 * (legA lam)^3 + 27 * (legB lam)^2 = -(lam^2 * (lam - 1)^2)`. -/
theorem leg_disc_identity (h3 : (3 : K) ≠ 0) (lam : K) :
    4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2) := by
  have h27 : (27 : K) ≠ 0 := twentySeven_ne_zero h3
  unfold legA legB
  field_simp [h3, h27]
  ring

/-- Exact target contract for `T-9765`: `R1084.H2 K` holds for every `[Field K]`. -/
theorem h2_proof : R1084.H2 K :=
  fun lam h3 => leg_disc_identity h3 lam

/-- Packaged discriminant form `swDisc (legA lam) (legB lam) = -(lam^2 * (lam - 1)^2)`. -/
theorem swDisc_leg (h3 : (3 : K) ≠ 0) (lam : K) :
    swDisc (legA lam) (legB lam) = -(lam ^ 2 * (lam - 1) ^ 2) :=
  leg_disc_identity h3 lam

/-- **Exact Nonsingularity Equivalence:** When `(3 : K) ≠ 0`, the short Weierstrass model
of `E_lam` is nonsingular (`4a^3 + 27b^2 ≠ 0`) iff `lam ≠ 0` and `lam ≠ 1`. -/
theorem leg_nonsingular_iff (h3 : (3 : K) ≠ 0) (lam : K) :
    4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 ≠ 0 ↔ lam ≠ 0 ∧ lam ≠ 1 := by
  rw [leg_disc_identity h3 lam]
  constructor
  · intro hne
    have hprod : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 := neg_ne_zero.mp hne
    refine ⟨?_, ?_⟩
    · intro h0
      apply hprod
      rw [h0]
      ring
    · intro h1
      apply hprod
      rw [h1]
      ring
  · rintro ⟨h0, h1⟩
    have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hsub))

/-- **Anharmonic Symmetry (`lam ↦ 1 - lam`):** `legA` is invariant, `legB` negates, and the
discriminant `4a^3 + 27b^2` is strictly invariant under `lam ↦ 1 - lam`. -/
theorem leg_one_sub_symmetry (h3 : (3 : K) ≠ 0) (lam : K) :
    legA (1 - lam) = legA lam ∧
      legB (1 - lam) = -legB lam ∧
      swDisc (legA (1 - lam)) (legB (1 - lam)) = swDisc (legA lam) (legB lam) := by
  have h27 : (27 : K) ≠ 0 := twentySeven_ne_zero h3
  refine ⟨?_, ?_, ?_⟩
  · unfold legA
    field_simp [h3]
    ring
  · unfold legB
    field_simp [h27]
    ring
  · rw [swDisc_leg h3 (1 - lam), swDisc_leg h3 lam]
    ring

/-- **Inversion Scaling (`lam ↦ lam⁻¹`):** For `lam ≠ 0`, the discriminant scales by `lam⁻⁶`. -/
theorem leg_inv_disc_scaling (h3 : (3 : K) ≠ 0) {lam : K} (hlam : lam ≠ 0) :
    swDisc (legA lam⁻¹) (legB lam⁻¹) = lam⁻¹ ^ 6 * swDisc (legA lam) (legB lam) := by
  rw [swDisc_leg h3 lam⁻¹, swDisc_leg h3 lam]
  field_simp [hlam]
  ring

/-- **Corollary (Classical Legendre `j`-Invariant Formula):** For `(3 : K) ≠ 0`, `lam ≠ 0`,
and `lam ≠ 1`, `1728 * 4 * (legA lam)^3 / (4 * (legA lam)^3 + 27 * (legB lam)^2) =
256 * (lam^2 - lam + 1)^3 / (lam^2 * (lam - 1)^2)`. -/
theorem leg_j_invariant (h3 : (3 : K) ≠ 0) {lam : K} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    1728 * (4 * (legA lam) ^ 3) / (4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2) =
      256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) := by
  rw [leg_disc_identity h3 lam]
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hsub)
  have hneg : -(lam ^ 2 * (lam - 1) ^ 2) ≠ 0 := neg_ne_zero.mpr hden
  unfold legA
  field_simp [h3, hden, hneg]
  ring

end MainTheorems

end R1084
