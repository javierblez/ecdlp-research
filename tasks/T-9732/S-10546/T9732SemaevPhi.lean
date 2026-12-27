import Mathlib.Tactic

/-!
# T-9732 (Wave R984 Step 2): Strict CM `φ`-Homogeneity of the `a = 0` Semaev `S_3` Polynomial

In `namespace R984`, we define `semaevS3` and `H2` matching the R984 reduction on `T-0104`,
and prove `theorem h2_proof {K : Type*} [Field K] : R984.H2 K` over an arbitrary `[Field K]`
(all characteristics, purely constructive `[propext, Quot.sound]`), together with the exact
polynomial cofactor identity, `φ²` and arbitrary-iterate `φⁿ` homogeneity, orbit sum zero,
orbit product cube, vanishing-set invariance `S_3(β x_i) = 0 ↔ S_3(x_i) = 0`, and universal
CM-orbit collinearity vanishing `semaevS3 b x (β * x) (β ^ 2 * x) = 0`.
-/

namespace R984

/-- `a = 0` specialization of the 3rd Semaev summation polynomial on `E_b : y^2 = x^3 + b`. -/
def semaevS3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- Target contract `R984.H2`: strict CM `φ`-homogeneity of `semaevS3` under `β^2 + β + 1 = 0`. -/
def H2 (K : Type*) [Field K] : Prop :=
  ∀ (β b x1 x2 x3 : K), β ^ 2 + β + 1 = 0 →
    semaevS3 b (β * x1) (β * x2) (β * x3) = β * semaevS3 b x1 x2 x3

/-- `β^2 + β + 1 = 0` implies `β^3 = 1` over any `[CommRing R]`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] {β : R} (hβ : β ^ 2 + β + 1 = 0) :
    β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

/-- Exact polynomial cofactor identity showing how `β^2 + β + 1` divides the homogeneity defect. -/
theorem semaevS3_phi_cofactor {R : Type*} [CommRing R] (β b x1 x2 x3 : R) :
    semaevS3 b (β * x1) (β * x2) (β * x3) - β * semaevS3 b x1 x2 x3 =
      β * (β - 1) * (β ^ 2 + β + 1) *
        ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * x1 * x2 * x3 + (x1 * x2) ^ 2) := by
  unfold semaevS3
  ring

/-- Purely constructive `[CommRing R]` CM `φ`-homogeneity of `semaevS3`. -/
theorem semaevS3_phi_ring {R : Type*} [CommRing R] {β : R} (b x1 x2 x3 : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b (β * x1) (β * x2) (β * x3) = β * semaevS3 b x1 x2 x3 := by
  have hc := semaevS3_phi_cofactor β b x1 x2 x3
  rw [hβ] at hc
  linear_combination hc

/-- Exact R984 Step 2 target theorem over any `[Field K]` (all characteristics, constructive). -/
theorem h2_proof {K : Type*} [Field K] : R984.H2 K := by
  intro β b x1 x2 x3 hβ
  exact semaevS3_phi_ring b x1 x2 x3 hβ

/-- `φ²`-homogeneity: `semaevS3 b (β^2 * x1) (β^2 * x2) (β^2 * x3) = β^2 * semaevS3 b x1 x2 x3`. -/
theorem semaevS3_phi2_ring {R : Type*} [CommRing R] {β : R} (b x1 x2 x3 : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b (β ^ 2 * x1) (β ^ 2 * x2) (β ^ 2 * x3) = β ^ 2 * semaevS3 b x1 x2 x3 := by
  have h1 : β ^ 2 * x1 = β * (β * x1) := by ring
  have h2 : β ^ 2 * x2 = β * (β * x2) := by ring
  have h3 : β ^ 2 * x3 = β * (β * x3) := by ring
  rw [h1, h2, h3, semaevS3_phi_ring b _ _ _ hβ, semaevS3_phi_ring b _ _ _ hβ]
  ring

/-- Arbitrary-iterate homogeneity `semaevS3 b (β^n * x_i) = β^n * semaevS3 b x_i`. -/
theorem semaevS3_phi_iterate {R : Type*} [CommRing R] {β : R} (b x1 x2 x3 : R)
    (hβ : β ^ 2 + β + 1 = 0) (n : ℕ) :
    semaevS3 b (β ^ n * x1) (β ^ n * x2) (β ^ n * x3) = β ^ n * semaevS3 b x1 x2 x3 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have h1 : β ^ (k + 1) * x1 = β * (β ^ k * x1) := by ring
    have h2 : β ^ (k + 1) * x2 = β * (β ^ k * x2) := by ring
    have h3 : β ^ (k + 1) * x3 = β * (β ^ k * x3) := by ring
    rw [h1, h2, h3, semaevS3_phi_ring b _ _ _ hβ, ih]
    ring

/-- The trace of `semaevS3` over a `φ`-orbit vanishes identically. -/
theorem semaevS3_phi_orbit_sum_zero {R : Type*} [CommRing R] {β : R} (b x1 x2 x3 : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b x1 x2 x3 +
      semaevS3 b (β * x1) (β * x2) (β * x3) +
      semaevS3 b (β ^ 2 * x1) (β ^ 2 * x2) (β ^ 2 * x3) = 0 := by
  rw [semaevS3_phi_ring b x1 x2 x3 hβ, semaevS3_phi2_ring b x1 x2 x3 hβ]
  linear_combination (semaevS3 b x1 x2 x3) * hβ

/-- The norm (product) of `semaevS3` over a `φ`-orbit equals `(semaevS3 b x1 x2 x3)^3`. -/
theorem semaevS3_phi_orbit_prod_cube {R : Type*} [CommRing R] {β : R} (b x1 x2 x3 : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b x1 x2 x3 *
      semaevS3 b (β * x1) (β * x2) (β * x3) *
      semaevS3 b (β ^ 2 * x1) (β ^ 2 * x2) (β ^ 2 * x3) =
    (semaevS3 b x1 x2 x3) ^ 3 := by
  have hcube := beta_cube_eq_one hβ
  rw [semaevS3_phi_ring b x1 x2 x3 hβ, semaevS3_phi2_ring b x1 x2 x3 hβ]
  linear_combination (semaevS3 b x1 x2 x3) ^ 3 * hcube

/-- Exact vanishing-set invariance of `semaevS3` under `φ` over any `[Field K]`. -/
theorem semaevS3_phi_zero_iff {K : Type*} [Field K] {β : K} (b x1 x2 x3 : K)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b (β * x1) (β * x2) (β * x3) = 0 ↔ semaevS3 b x1 x2 x3 = 0 := by
  have hne : β ≠ 0 := by
    intro h0
    rw [h0] at hβ
    norm_num at hβ
  rw [semaevS3_phi_ring b x1 x2 x3 hβ]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hne, fun h => by rw [h, mul_zero]⟩

/-- Universal CM-orbit collinearity vanishing: `P + φ(P) + φ²(P) = O` gives
    `semaevS3 b x (β * x) (β^2 * x) = 0` identically for all `b, x`. -/
theorem semaevS3_phi_orbit_vanish {R : Type*} [CommRing R] {β : R} (b x : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    semaevS3 b x (β * x) (β ^ 2 * x) = 0 := by
  have heq : semaevS3 b x (β * x) (β ^ 2 * x) =
      (β * x ^ 2 * (β ^ 2 + β + 1)) ^ 2 -
        4 * (x * (β ^ 2 + β + 1)) * (β ^ 3 * x ^ 3 + b) := by
    unfold semaevS3
    ring
  rw [heq, hβ]
  ring

end R984
