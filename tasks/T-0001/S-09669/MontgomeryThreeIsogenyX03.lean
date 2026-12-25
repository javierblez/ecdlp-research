import Mathlib

namespace ECDLP.MontgomeryThreeIsogeny

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Universal Montgomery 3-torsion equation from cleared parameter `4 * x3^3 * A = 1 - 6 * x3^2 - 3 * x3^4`. -/
theorem mont3_torsion_eq (x3 A : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) :
    3 * x3 ^ 4 + 4 * A * x3 ^ 3 + 6 * x3 ^ 2 - 1 = 0 := by
  linear_combination hA

/-- Costello-Hisil / Renes image coefficient relation `A' = (A * x3 - 6 * x3^2 + 6) * x3` (cleared by `4 * x3`). -/
theorem mont3_image_coeff_rel (x3 A Ap : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4)
    (hAp : 4 * x3 * Ap = 1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) :
    4 * x3 * Ap = 4 * x3 ^ 3 * A - 24 * x3 ^ 4 + 24 * x3 ^ 2 := by
  linear_combination hAp - hA

/-- Exact source Montgomery non-singularity factorization `(4 * x3^3)^2 * (A^2 - 4) = (x3^2 - 1)^3 * (9 * x3^2 - 1)`. -/
theorem mont3_source_disc_factor (x3 A : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) :
    (4 * x3 ^ 3) ^ 2 * (A ^ 2 - 4) = (x3 ^ 2 - 1) ^ 3 * (9 * x3 ^ 2 - 1) := by
  have h1 : (4 * x3 ^ 3) ^ 2 * A ^ 2 = (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) ^ 2 := by
    calc
      (4 * x3 ^ 3) ^ 2 * A ^ 2 = (4 * x3 ^ 3 * A) ^ 2 := by ring
      _ = (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) ^ 2 := by rw [hA]
  linear_combination h1

/-- Exact image Montgomery non-singularity factorization `(4 * x3)^2 * (Ap^2 - 4) = (x3^2 - 1) * (9 * x3^2 - 1)^3`. -/
theorem mont3_image_disc_factor (x3 Ap : R)
    (hAp : 4 * x3 * Ap = 1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) :
    (4 * x3) ^ 2 * (Ap ^ 2 - 4) = (x3 ^ 2 - 1) * (9 * x3 ^ 2 - 1) ^ 3 := by
  have h1 : (4 * x3) ^ 2 * Ap ^ 2 = (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) ^ 2 := by
    calc
      (4 * x3) ^ 2 * Ap ^ 2 = (4 * x3 * Ap) ^ 2 := by ring
      _ = (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) ^ 2 := by rw [hAp]
  linear_combination h1

/-- Exact cleared-denominator Costello-Hisil / Renes 3-isogeny curve preservation over any `CommRing R`. -/
theorem mont3_isogeny_curve_preservation_cleared (x3 A Ap B x y : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4)
    (hAp : 4 * x3 * Ap = 1 + 18 * x3 ^ 2 - 27 * x3 ^ 4)
    (hE : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let U := x * x3 - 1
    let V := x - x3
    let W := x3 * x ^ 2 + (1 - 3 * x3 ^ 2) * x + x3
    let Xp := x * U ^ 2
    let Zp := V ^ 2
    let Yp := y * U * W
    let Bp := B * x3 ^ 2
    4 * x3 ^ 3 * (Bp * Yp ^ 2) =
      4 * x3 ^ 3 * (Xp ^ 3 + Xp * Zp ^ 2) + (4 * x3 ^ 3 * Ap) * (Xp ^ 2 * Zp) := by
  dsimp only
  have hE_scaled : 4 * x3 ^ 3 * (B * y ^ 2) =
      4 * x3 ^ 3 * (x ^ 3 + x) + (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) * x ^ 2 := by
    linear_combination (4 * x3 ^ 3) * hE + x ^ 2 * hA
  have hAp_scaled : 4 * x3 ^ 3 * Ap = x3 ^ 2 * (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) := by
    linear_combination x3 ^ 2 * hAp
  linear_combination
    (x3 ^ 2 * (x * x3 - 1) ^ 2 * (x3 * x ^ 2 + (1 - 3 * x3 ^ 2) * x + x3) ^ 2) * hE_scaled -
      (x ^ 2 * (x * x3 - 1) ^ 4 * (x - x3) ^ 2) * hAp_scaled

/-- Cleared numerator factorization proving `phi3_hat o phi3` reproduces the Montgomery tripling numerator. -/
theorem mont3_dual_tripling_num_factor (x3 A x : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) :
    (x * x3 - 1) * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) =
      x3 ^ 3 * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) := by
  linear_combination x * hA

/-- Cleared denominator factorization proving `phi3_hat o phi3` reproduces the Montgomery 3-division polynomial. -/
theorem mont3_dual_tripling_den_factor (x3 A x : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) :
    (x - x3) * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) =
      x3 ^ 3 * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) := by
  linear_combination -x ^ 3 * hA

/-- Exact `X_0(3)` Hauptmodul polynomial identities (`u = x3^2`) linking `t = (9u - 1) / (u^2(u - 1))` to `j(E)` and `j(E')`. -/
theorem mont3_x03_hauptmodul_ring_identities (u : R) :
    (9 * u - 1) + 27 * u ^ 2 * (u - 1) = (3 * u - 1) ^ 3 ∧
    (3 * u - 1) * (3 * u ^ 3 - 3 * u ^ 2 + 9 * u - 1) =
      9 * u ^ 4 - 12 * u ^ 3 + 30 * u ^ 2 - 12 * u + 1 ∧
    (3 * u - 1) * (243 * u ^ 3 - 243 * u ^ 2 + 9 * u - 1) =
      729 * u ^ 4 - 972 * u ^ 3 + 270 * u ^ 2 - 12 * u + 1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Exact `A^2 - 3` and `Ap^2 - 3` cleared expressions for the Montgomery `j`-invariant numerators. -/
theorem mont3_j_numerator_identities (x3 A Ap : R)
    (hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4)
    (hAp : 4 * x3 * Ap = 1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) :
    let u := x3 ^ 2
    (4 * x3 ^ 3) ^ 2 * (A ^ 2 - 3) = 9 * u ^ 4 - 12 * u ^ 3 + 30 * u ^ 2 - 12 * u + 1 ∧
    (4 * x3) ^ 2 * (Ap ^ 2 - 3) = 729 * u ^ 4 - 972 * u ^ 3 + 270 * u ^ 2 - 12 * u + 1 := by
  dsimp only
  have h1 : (4 * x3 ^ 3) ^ 2 * A ^ 2 = (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) ^ 2 := by
    calc
      (4 * x3 ^ 3) ^ 2 * A ^ 2 = (4 * x3 ^ 3 * A) ^ 2 := by ring
      _ = (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) ^ 2 := by rw [hA]
  have h2 : (4 * x3) ^ 2 * Ap ^ 2 = (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) ^ 2 := by
    calc
      (4 * x3) ^ 2 * Ap ^ 2 = (4 * x3 * Ap) ^ 2 := by ring
      _ = (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) ^ 2 := by rw [hAp]
  exact ⟨by linear_combination h1, by linear_combination h2⟩

end CommRingIdentities

section FieldTheorems

variable {K : Type*} [Field K]

private lemma four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by ring
  rw [h]
  exact mul_ne_zero h2 h2

private lemma nine_ne_zero (h3 : (3 : K) ≠ 0) : (9 : K) ≠ 0 := by
  have h : (9 : K) = 3 * 3 := by ring
  rw [h]
  exact mul_ne_zero h3 h3

private lemma sixteen_ne_zero (h2 : (2 : K) ≠ 0) : (16 : K) ≠ 0 := by
  have h : (16 : K) = 4 * 4 := by ring
  rw [h]
  exact mul_ne_zero (four_ne_zero h2) (four_ne_zero h2)

/-- Affine Costello-Hisil / Renes Montgomery 3-isogeny curve preservation over any field `K` (`char K ≠ 2`). -/
theorem mont3_isogeny_curve_preservation_field (x3 B x y : K)
    (h2 : (2 : K) ≠ 0) (hx3 : x3 ≠ 0) (hV : x - x3 ≠ 0)
    (hE : B * y ^ 2 = x ^ 3 + ((1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)) * x ^ 2 + x) :
    let Ap := (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)
    let Bp := B * x3 ^ 2
    let xp := x * (x * x3 - 1) ^ 2 / (x - x3) ^ 2
    let yp := y * (x * x3 - 1) * (x3 * x ^ 2 + (1 - 3 * x3 ^ 2) * x + x3) / (x - x3) ^ 3
    Bp * yp ^ 2 = xp ^ 3 + Ap * xp ^ 2 + xp := by
  dsimp only
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h4x3 : 4 * x3 ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 hx3)
  have hA : 4 * x3 ^ 3 * ((1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)) =
      1 - 6 * x3 ^ 2 - 3 * x3 ^ 4 := by
    field_simp [h4, hx3]
  have hAp : 4 * x3 * ((1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)) =
      1 + 18 * x3 ^ 2 - 27 * x3 ^ 4 := by
    field_simp [h4, hx3]
  have hcl := mont3_isogeny_curve_preservation_cleared x3
    ((1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3))
    ((1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)) B x y hA hAp hE
  dsimp only at hcl
  have h4Ap : 4 * x3 ^ 3 * ((1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)) =
      x3 ^ 2 * (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) := by
    field_simp [h4, hx3]
  rw [h4Ap] at hcl
  have hgoal_scaled :
      4 * x3 ^ 3 * (B * x3 ^ 2 * (y * (x * x3 - 1) * (x3 * x ^ 2 + (1 - 3 * x3 ^ 2) * x + x3)) ^ 2 * (4 * x3)) =
      4 * x3 ^ 3 * ((x * (x * x3 - 1) ^ 2) ^ 3 * (4 * x3) +
        (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) * (x * (x * x3 - 1) ^ 2) ^ 2 * (x - x3) ^ 2 +
        x * (x * x3 - 1) ^ 2 * (x - x3) ^ 4 * (4 * x3)) := by
    linear_combination (4 * x3) * hcl
  have hgoal := mul_left_cancel₀ h4x3 hgoal_scaled
  field_simp [h4, hx3, hV]
  linear_combination hgoal

/-- Rational Fricke dual 3-isogeny parameter `x3_hat = -1 / (3 * x3)` swaps `A <-> Ap` and maps `B' -> B / 9`. -/
theorem mont3_fricke_involution (x3 B : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx3 : x3 ≠ 0) :
    let x3h := -1 / (3 * x3)
    (-1 / (3 * x3h) = x3) ∧
    ((1 - 6 * x3h ^ 2 - 3 * x3h ^ 4) / (4 * x3h ^ 3) =
      (1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)) ∧
    ((1 + 18 * x3h ^ 2 - 27 * x3h ^ 4) / (4 * x3h) =
      (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)) ∧
    ((B * x3 ^ 2) * x3h ^ 2 = B / 9) := by
  dsimp only
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h9 : (9 : K) ≠ 0 := nine_ne_zero h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [h3, hx3]
  · field_simp [h4, h3, hx3]
    ring
  · field_simp [h4, h3, hx3]
    ring
  · field_simp [h3, h9, hx3]
    ring

/-- Exact composition of `x`-coordinates `phi3_hat(phi3(x))` equals the Montgomery tripling rational function `x([3]P)`. -/
theorem mont3_dual_composition_x_tripling (x3 x : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx3 : x3 ≠ 0)
    (hV : x - x3 ≠ 0)
    (hD : 3 * x ^ 4 + 4 * ((1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)) * x ^ 3 +
            6 * x ^ 2 - 1 ≠ 0) :
    let A := (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)
    let xp := x * (x * x3 - 1) ^ 2 / (x - x3) ^ 2
    let x3h := -1 / (3 * x3)
    xp * (xp * x3h - 1) ^ 2 / (xp - x3h) ^ 2 =
      x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 /
        (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) ^ 2 := by
  dsimp only
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  set A : K := (1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)
  have hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4 := by
    dsimp only [A]
    field_simp [h4, hx3]
  have hnum_fac := mont3_dual_tripling_num_factor x3 A x hA
  have hden_fac := mont3_dual_tripling_den_factor x3 A x hA
  have hinner : 3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2 ≠ 0 := by
    intro hzero
    have hprod : x3 ^ 3 * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) = 0 := by
      rw [← hden_fac, hzero, mul_zero]
    exact mul_ne_zero (pow_ne_zero 3 hx3) hD hprod
  have hxp_sub : x * (x * x3 - 1) ^ 2 / (x - x3) ^ 2 - -1 / (3 * x3) =
      (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) / (3 * x3 * (x - x3) ^ 2) := by
    field_simp [h3, hx3, hV]
    ring
  have hxp_mul : x * (x * x3 - 1) ^ 2 / (x - x3) ^ 2 * (-1 / (3 * x3)) - 1 =
      -(x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) / (3 * x3 * (x - x3) ^ 2) := by
    field_simp [h3, hx3, hV]
    ring
  rw [hxp_sub, hxp_mul]
  have h3x3V2 : 3 * x3 * (x - x3) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3 hx3) (pow_ne_zero 2 hV)
  clear hxp_sub hxp_mul
  have hsq_num :
      ((x * x3 - 1) * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2)) ^ 2 =
      (x3 ^ 3 * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3)) ^ 2 := by
    rw [hnum_fac]
  have hsq_den :
      ((x - x3) * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2)) ^ 2 =
      (x3 ^ 3 * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1)) ^ 2 := by
    rw [hden_fac]
  have hgoal_scaled :
      x3 ^ 6 * (x * (x * x3 - 1) ^ 2 * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) ^ 2 *
        (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) ^ 2) =
      x3 ^ 6 * (x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 *
        ((x - x3) ^ 2 * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) ^ 2)) := by
    calc
      x3 ^ 6 * (x * (x * x3 - 1) ^ 2 * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) ^ 2 *
          (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) ^ 2)
        = x * ((x * x3 - 1) * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2)) ^ 2 *
          (x3 ^ 3 * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1)) ^ 2 := by ring
      _ = x * (x3 ^ 3 * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3)) ^ 2 *
          ((x - x3) * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2)) ^ 2 := by
        rw [hsq_num, ← hsq_den]
      _ = x3 ^ 6 * (x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 *
          ((x - x3) ^ 2 * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) ^ 2)) := by ring
  have hgoal := mul_left_cancel₀ (pow_ne_zero 6 hx3) hgoal_scaled
  have hL_eq :
      x * (x * x3 - 1) ^ 2 / (x - x3) ^ 2 *
        (-(x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) / (3 * x3 * (x - x3) ^ 2)) ^ 2 /
        ((3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) / (3 * x3 * (x - x3) ^ 2)) ^ 2 =
      (x * (x * x3 - 1) ^ 2 * (x * (x * x3 - 1) ^ 2 + 3 * x3 * (x - x3) ^ 2) ^ 2) /
        ((x - x3) ^ 2 * (3 * x3 * x * (x * x3 - 1) ^ 2 + (x - x3) ^ 2) ^ 2) := by
    field_simp [hV, hinner, h3x3V2]
  rw [hL_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hV) (pow_ne_zero 2 hinner)) (pow_ne_zero 2 hD)]
  exact hgoal

/-- Exact `X_0(3)` Hauptmodul `j`-invariant formulas and Fricke involution `t(x3) * t(x3_hat) = 729`. -/
theorem mont3_x03_hauptmodul_j_invariants (x3 : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx3 : x3 ≠ 0)
    (hu1 : x3 ^ 2 - 1 ≠ 0) (hu9 : 9 * x3 ^ 2 - 1 ≠ 0) :
    let u := x3 ^ 2
    let A := (1 - 6 * u - 3 * u ^ 2) / (4 * x3 ^ 3)
    let Ap := (1 + 18 * u - 27 * u ^ 2) / (4 * x3)
    let t := (9 * u - 1) / (u ^ 2 * (u - 1))
    let uh := (-1 / (3 * x3)) ^ 2
    let th := (9 * uh - 1) / (uh ^ 2 * (uh - 1))
    (256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) = (t + 27) * (t + 3) ^ 3 / t) ∧
    (256 * (Ap ^ 2 - 3) ^ 3 / (Ap ^ 2 - 4) = (t + 27) * (t + 243) ^ 3 / t ^ 3) ∧
    (t * th = 729) := by
  dsimp only
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h9 : (9 : K) ≠ 0 := nine_ne_zero h3
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero h2
  set u : K := x3 ^ 2
  have hu : u ≠ 0 := pow_ne_zero 2 hx3
  set A : K := (1 - 6 * u - 3 * u ^ 2) / (4 * x3 ^ 3)
  set Ap : K := (1 + 18 * u - 27 * u ^ 2) / (4 * x3)
  have hA : 4 * x3 ^ 3 * A = 1 - 6 * x3 ^ 2 - 3 * x3 ^ 4 := by
    dsimp only [A, u]
    field_simp [h4, hx3]
  have hAp : 4 * x3 * Ap = 1 + 18 * x3 ^ 2 - 27 * x3 ^ 4 := by
    dsimp only [Ap, u]
    field_simp [h4, hx3]
  have hnum := mont3_j_numerator_identities x3 A Ap hA hAp
  dsimp only at hnum
  have hA2m3 : A ^ 2 - 3 = (9 * u ^ 4 - 12 * u ^ 3 + 30 * u ^ 2 - 12 * u + 1) / (16 * u ^ 3) := by
    have h := hnum.1
    field_simp [h16, hu]
    dsimp only [u] at h ⊢
    linear_combination h
  have hAp2m3 : Ap ^ 2 - 3 = (729 * u ^ 4 - 972 * u ^ 3 + 270 * u ^ 2 - 12 * u + 1) / (16 * u) := by
    have h := hnum.2
    field_simp [h16, hu]
    dsimp only [u] at h ⊢
    linear_combination h
  have hA2m4 : A ^ 2 - 4 = (u - 1) ^ 3 * (9 * u - 1) / (16 * u ^ 3) := by
    have h := mont3_source_disc_factor x3 A hA
    field_simp [h16, hu]
    dsimp only [u] at h ⊢
    linear_combination h
  have hAp2m4 : Ap ^ 2 - 4 = (u - 1) * (9 * u - 1) ^ 3 / (16 * u) := by
    have h := mont3_image_disc_factor x3 Ap hAp
    field_simp [h16, hu]
    dsimp only [u] at h ⊢
    linear_combination h
  have hring := mont3_x03_hauptmodul_ring_identities u
  set t : K := (9 * u - 1) / (u ^ 2 * (u - 1))
  have ht_add27 : t + 27 = (3 * u - 1) ^ 3 / (u ^ 2 * (u - 1)) := by
    dsimp only [t]
    field_simp [hu, hu1]
    linear_combination hring.1
  have ht_add3 : t + 3 = (3 * u ^ 3 - 3 * u ^ 2 + 9 * u - 1) / (u ^ 2 * (u - 1)) := by
    dsimp only [t]
    field_simp [hu, hu1]
    ring
  have ht_add243 : t + 243 = (243 * u ^ 3 - 243 * u ^ 2 + 9 * u - 1) / (u ^ 2 * (u - 1)) := by
    dsimp only [t]
    field_simp [hu, hu1]
    ring
  have ht_ne : t ≠ 0 := div_ne_zero hu9 (mul_ne_zero (pow_ne_zero 2 hu) hu1)
  have hA2m4_ne : A ^ 2 - 4 ≠ 0 := by
    rw [hA2m4]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hu1) hu9) (mul_ne_zero h16 (pow_ne_zero 3 hu))
  have hAp2m4_ne : Ap ^ 2 - 4 ≠ 0 := by
    rw [hAp2m4]
    exact div_ne_zero (mul_ne_zero hu1 (pow_ne_zero 3 hu9)) (mul_ne_zero h16 hu)
  refine ⟨?_, ?_, ?_⟩
  · rw [hA2m3, hA2m4, ht_add27, ht_add3]
    dsimp only [t]
    field_simp [h16, hu, hu1, hu9]
    have hcub :
        ((3 * u - 1) * (3 * u ^ 3 - 3 * u ^ 2 + 9 * u - 1)) ^ 3 =
        (9 * u ^ 4 - 12 * u ^ 3 + 30 * u ^ 2 - 12 * u + 1) ^ 3 := by
      rw [hring.2.1]
    linear_combination -hcub
  · rw [hAp2m3, hAp2m4, ht_add27, ht_add243]
    dsimp only [t]
    field_simp [h16, hu, hu1, hu9]
    have hcub :
        ((3 * u - 1) * (243 * u ^ 3 - 243 * u ^ 2 + 9 * u - 1)) ^ 3 =
        (729 * u ^ 4 - 972 * u ^ 3 + 270 * u ^ 2 - 12 * u + 1) ^ 3 := by
      rw [hring.2.2]
    linear_combination -hcub
  · have huh_eq : (-1 / (3 * x3)) ^ 2 = 1 / (9 * u) := by
      dsimp only [u]
      field_simp [h3, h9, hx3]
      ring
    have hth_eq :
        (9 * (-1 / (3 * x3)) ^ 2 - 1) / (((-1 / (3 * x3)) ^ 2) ^ 2 * ((-1 / (3 * x3)) ^ 2 - 1)) =
        729 * (u ^ 2 * (u - 1)) / (9 * u - 1) := by
      rw [huh_eq]
      have h1m9u : 1 - 9 * u ≠ 0 := by
        intro hzero
        apply hu9
        linear_combination -hzero
      field_simp [h9, hu, hu9, h1m9u]
      ring
    rw [hth_eq]
    dsimp only [t]
    field_simp [hu, hu1, hu9]

/-- The `j = 0` self-3-isogeny locus: `3 * x3^2 = 1` forces `A^2 = 3` and `Ap^2 = 3` (hence `j(E) = j(E') = 0`). -/
theorem mont3_j0_self_isogeny_locus (x3 : K)
    (h2 : (2 : K) ≠ 0) (hx3 : x3 ≠ 0) (h3u : 3 * x3 ^ 2 = 1) :
    ((1 - 6 * x3 ^ 2 - 3 * x3 ^ 4) / (4 * x3 ^ 3)) ^ 2 = 3 ∧
    ((1 + 18 * x3 ^ 2 - 27 * x3 ^ 4) / (4 * x3)) ^ 2 = 3 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero h2
  constructor
  · field_simp [h4, h16, hx3]
    linear_combination (3 * x3 ^ 6 - 3 * x3 ^ 4 + 9 * x3 ^ 2 - 1) * h3u
  · field_simp [h4, h16, hx3]
    linear_combination (243 * x3 ^ 6 - 243 * x3 ^ 4 + 9 * x3 ^ 2 - 1) * h3u

end FieldTheorems

section AbstractECDLPTransfer

/-- Abstract lossless prime-subgroup ECDLP transfer across any degree-3 isogeny `(phi, phi_hat)` with `phi_hat o phi = [3]` when `gcd(3, r) = 1`. -/
theorem prime_subgroup_three_isogeny_ecdlp_transfer
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (φ_hat : H →+ G)
    (hcomp : ∀ P : G, φ_hat (φ P) = 3 • P)
    (P : G) (r : ℕ) (hord : r • P = 0) (hcop : Nat.Coprime 3 r)
    (a b : ℕ) :
    φ (a • P) = φ (b • P) ↔ a • P = b • P := by
  constructor
  · intro hEq
    have h3 : (3 * a) • P = (3 * b) • P := by
      have h1 : φ_hat (φ (a • P)) = φ_hat (φ (b • P)) := congrArg φ_hat hEq
      rw [hcomp, hcomp] at h1
      simpa [mul_nsmul, Nat.mul_comm] using h1
    have hdiff : ((3 : ℤ) * ((a : ℤ) - (b : ℤ))) • P = 0 := by
      have h1z : ((3 : ℤ) * (a : ℤ)) • P = ((3 : ℤ) * (b : ℤ)) • P := by
        have ha : ((3 * a : ℕ) : ℤ) • P = (3 * a) • P := natCast_zsmul P (3 * a)
        have hb : ((3 * b : ℕ) : ℤ) • P = (3 * b) • P := natCast_zsmul P (3 * b)
        have hcast : ((3 * a : ℕ) : ℤ) • P = ((3 * b : ℕ) : ℤ) • P := by
          rw [ha, hb, h3]
        simpa [Nat.cast_mul] using hcast
      have hsub : ((3 : ℤ) * (a : ℤ) - (3 : ℤ) * (b : ℤ)) • P = 0 := by
        rw [sub_zsmul, h1z, add_neg_cancel]
      have hfac : (3 : ℤ) * ((a : ℤ) - (b : ℤ)) = (3 : ℤ) * (a : ℤ) - (3 : ℤ) * (b : ℤ) := by
        ring
      rw [hfac]
      exact hsub
    have hr_z : (r : ℤ) • P = 0 := by
      rw [natCast_zsmul]
      exact hord
    have hbez : (1 : ℤ) = (3 : ℤ) * Nat.gcdA 3 r + (r : ℤ) * Nat.gcdB 3 r := by
      have h := Nat.gcd_eq_gcd_ab 3 r
      rw [hcop.gcd_eq_one] at h
      simpa using h
    have h1eq : ((a : ℤ) - (b : ℤ)) • P = 0 := by
      have hlin : (a : ℤ) - (b : ℤ) =
          Nat.gcdA 3 r * ((3 : ℤ) * ((a : ℤ) - (b : ℤ))) +
          (Nat.gcdB 3 r * ((a : ℤ) - (b : ℤ))) * (r : ℤ) := by
        linear_combination ((a : ℤ) - (b : ℤ)) * hbez
      rw [hlin, add_zsmul,
        mul_zsmul P (Nat.gcdA 3 r) ((3 : ℤ) * ((a : ℤ) - (b : ℤ))),
        mul_zsmul P (Nat.gcdB 3 r * ((a : ℤ) - (b : ℤ))) (r : ℤ),
        hdiff, hr_z, smul_zero, smul_zero, add_zero]
    have heqz : (a : ℤ) • P = (b : ℤ) • P := by
      rw [sub_zsmul] at h1eq
      exact add_neg_eq_zero.mp h1eq
    rw [natCast_zsmul, natCast_zsmul] at heqz
    exact heqz
  · intro hEq
    exact congrArg φ hEq

end AbstractECDLPTransfer

end ECDLP.MontgomeryThreeIsogeny
