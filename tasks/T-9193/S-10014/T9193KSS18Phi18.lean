import Mathlib.Tactic

namespace ECDLP.R418J0

/-!
# KSS18 Frobenius-Cube CM Identity and `Φ₁₈(p)` Divisibility (`ECDLP.R418J0.H2`)

For the Kachisa–Schaefer–Scott embedding-degree `k = 18` (`j = 0`, `D = -3`)
pairing-friendly family parametrized by `u = 7 w`:
- `t(w) = 343 w⁴ + 16 w + 1`
- `r(w) = 343 w⁶ + 37 w³ + 1`
- `λ(w) = 343 w³ + 18`
- `p₃(w) = 3 p(7 w) = 823543 w⁸ + 588245 w⁷ + 117649 w⁶ + 88837 w⁵ + 64484 w⁴ + 12691 w³ + 2401 w² + 1763 w + 343`

Over an arbitrary commutative ring `[CommRing R]`, we machine-check:
1. Cofactor relation `p₃(w) - 3(t(w) - 1) = 343(7 w² + 5 w + 1) r(w)` and
   `D = -3` CM norm `4 p₃(w) - 3 t(w)² = y₃(w)²`.
2. Primitive cube-root relation `λ(w)² + λ(w) + 1 = 343 r(w)`.
3. Frobenius-cube CM identity
   `(t(w) - 1)³ + λ(w) = (117649 w⁶ + 3773 w³ + 18) r(w)`.
4. Scaled Frobenius-cube congruence `∃ q₃ ∈ R, p₃(w)³ + 27 λ(w) = q₃ r(w)`.
5. Exact `Φ₁₈` divisibility
   `∃ q ∈ R, p₃(w)⁶ - 27 p₃(w)³ + 729 = q · r(w)`,
   establishing `r(w) ∣ Φ₁₈(p(7 w))` cleanly via structural reduction without
   expanding degree-48 polynomials.
-/

/-- KSS18 Frobenius trace `t(w)` at `u = 7 w`. -/
def kss18T {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 4 + 16 * w + 1

/-- KSS18 subgroup order polynomial `r(w)` at `u = 7 w`. -/
def kss18R {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 6 + 37 * w ^ 3 + 1

/-- KSS18 CM endomorphism eigenvalue `λ(w) = 343 w³ + 18`. -/
def kss18Lam {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 3 + 18

/-- KSS18 scaled field characteristic `p₃(w) = 3 p(7 w)`. -/
def kss18P3 {R : Type*} [CommRing R] (w : R) : R :=
  823543 * w ^ 8 + 588245 * w ^ 7 + 117649 * w ^ 6 + 88837 * w ^ 5
    + 64484 * w ^ 4 + 12691 * w ^ 3 + 2401 * w ^ 2 + 1763 * w + 343

/-- KSS18 scaled CM `y`-coordinate `y₃(w) = 3 y(7 w)`. -/
def kss18Y3 {R : Type*} [CommRing R] (w : R) : R :=
  1715 * w ^ 4 + 686 * w ^ 3 + 94 * w + 37

/-- Cofactor relation `p₃(w) + 3 - 3 t(w) = 343 (7 w² + 5 w + 1) r(w)`. -/
theorem kss18_cofactor {R : Type*} [CommRing R] (w : R) :
    kss18P3 w - 3 * (kss18T w - 1) = 343 * (7 * w ^ 2 + 5 * w + 1) * kss18R w := by
  unfold kss18P3 kss18T kss18R
  ring

/-- `D = -3` CM norm equation `4 p₃(w) - 3 t(w)² = y₃(w)²`. -/
theorem kss18_cm_norm {R : Type*} [CommRing R] (w : R) :
    4 * kss18P3 w - 3 * kss18T w ^ 2 = kss18Y3 w ^ 2 := by
  unfold kss18P3 kss18T kss18Y3
  ring

/-- `λ(w)` is a root of `X² + X + 1 = 0 (mod r(w))`: `λ(w)² + λ(w) + 1 = 343 r(w)`. -/
theorem kss18_lam_cyclotomic3 {R : Type*} [CommRing R] (w : R) :
    kss18Lam w ^ 2 + kss18Lam w + 1 = 343 * kss18R w := by
  unfold kss18Lam kss18R
  ring

/-- Exact Frobenius-cube CM identity:
    `(t(w) - 1)³ + λ(w) = (117649 w⁶ + 3773 w³ + 18) r(w)`. -/
theorem kss18_frobenius_cube_cm {R : Type*} [CommRing R] (w : R) :
    (kss18T w - 1) ^ 3 + kss18Lam w =
      (117649 * w ^ 6 + 3773 * w ^ 3 + 18) * kss18R w := by
  unfold kss18T kss18Lam kss18R
  ring

/-- Scaled Frobenius-cube congruence: `∃ q₃ ∈ R, p₃(w)³ + 27 λ(w) = q₃ · r(w)`. -/
theorem kss18_p3_cube_congruence {R : Type*} [CommRing R] (w : R) :
    ∃ q3 : R, kss18P3 w ^ 3 + 27 * kss18Lam w = q3 * kss18R w := by
  have hcof := kss18_cofactor w
  have hcube := kss18_frobenius_cube_cm w
  generalize kss18P3 w = P3 at hcof ⊢
  generalize kss18T w - 1 = S at hcof hcube
  generalize kss18Lam w = L at hcube ⊢
  generalize kss18R w = Rw at hcof hcube ⊢
  set cp : R := 343 * (7 * w ^ 2 + 5 * w + 1)
  set ct : R := 117649 * w ^ 6 + 3773 * w ^ 3 + 18
  have hP3 : P3 = 3 * S + cp * Rw := by linear_combination hcof
  refine ⟨27 * ct + 27 * S ^ 2 * cp + 9 * S * cp ^ 2 * Rw + cp ^ 3 * Rw ^ 2, ?_⟩
  rw [hP3]
  linear_combination 27 * hcube

/-- Exact `Φ₁₈` divisibility over any `[CommRing R]`:
    `∃ q ∈ R, p₃(w)⁶ - 27 p₃(w)³ + 729 = q · r(w)`
    (since `729 · Φ₁₈(p) = (3p)⁶ - 27 (3p)³ + 729`, this establishes `r(w) ∣ Φ₁₈(p(7w))`). -/
theorem kss18_phi18_divisibility {R : Type*} [CommRing R] (w : R) :
    ∃ q : R, kss18P3 w ^ 6 - 27 * kss18P3 w ^ 3 + 729 = q * kss18R w := by
  obtain ⟨q3, hq3⟩ := kss18_p3_cube_congruence w
  have hlam := kss18_lam_cyclotomic3 w
  generalize kss18P3 w = P3 at hq3 ⊢
  generalize kss18Lam w = L at hq3 hlam
  generalize kss18R w = Rw at hq3 hlam ⊢
  have hP3c : P3 ^ 3 = -27 * L + q3 * Rw := by linear_combination hq3
  have hP3s : P3 ^ 6 = (P3 ^ 3) ^ 2 := by ring
  refine ⟨729 * 343 + q3 ^ 2 * Rw - 54 * L * q3 - 27 * q3, ?_⟩
  rw [hP3s, hP3c]
  linear_combination 729 * hlam

/-- Field-level embedding-degree `Φ₁₈(p) = p⁶ - p³ + 1` divisibility corollary:
    whenever `3 * p = p₃(w)` and `3 ≠ 0`, `∃ q ∈ K, p⁶ - p³ + 1 = q · r(w)`. -/
theorem kss18_phi18_field_corollary {K : Type*} [Field K] {w p : K}
    (hp : 3 * p = kss18P3 w) (h3 : (3 : K) ≠ 0) :
    ∃ q : K, p ^ 6 - p ^ 3 + 1 = q * kss18R w := by
  obtain ⟨q, hq⟩ := kss18_phi18_divisibility w
  have h729 : (729 : K) ≠ 0 := by
    have : (729 : K) = (3 : K) ^ 6 := by norm_num
    rw [this]
    exact pow_ne_zero 6 h3
  refine ⟨q / 729, ?_⟩
  rw [← hp] at hq
  have hscaled : 729 * (p ^ 6 - p ^ 3 + 1) = q * kss18R w := by
    linear_combination hq
  field_simp [h729]
  linear_combination hscaled

/-- Bundled milestone theorem `ECDLP.R418J0.H2`: Frobenius-cube CM identity and
    `Φ₁₈(p)` divisibility over an arbitrary `[CommRing R]`. -/
theorem ecdlp_r418j0_h2 {R : Type*} [CommRing R] (w : R) :
    ((kss18T w - 1) ^ 3 + kss18Lam w =
        (117649 * w ^ 6 + 3773 * w ^ 3 + 18) * kss18R w)
      ∧ (∃ q : R, kss18P3 w ^ 6 - 27 * kss18P3 w ^ 3 + 729 = q * kss18R w) := by
  exact ⟨kss18_frobenius_cube_cm w, kss18_phi18_divisibility w⟩

end ECDLP.R418J0
