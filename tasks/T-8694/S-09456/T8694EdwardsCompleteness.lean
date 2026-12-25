import Mathlib.Tactic

/-!
# T-8694 (`ECDLP.R378.H1`): Bernstein–Lange completeness theorem for twisted Edwards curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or syntax extensions) in
namespace `ECDLP.R378`.

Over any field `K` with `(2 : K) ≠ 0`, `a = s ^ 2`, and non-square `d : K`
(`¬ IsSquare d`), every pair of points `(x1, y1), (x2, y2)` on the twisted
Edwards curve `E_{a, d} : a * x^2 + y^2 = 1 + d * x^2 * y^2` satisfies
  `1 + d * x1 * x2 * y1 * y2 ≠ 0` and `1 - d * x1 * x2 * y1 * y2 ≠ 0`.

We also formalize:
- exact cleared-denominator curve preservation of unified twisted Edwards
  addition over any commutative ring `R`,
- complete affine closure combining `H1` with curve preservation over `K`,
- the universal square-`d` converse (`d = t^2`, `t ≠ 0`): every point
  `(x1, y1)` on `E_{a, d}` with `x1 * y1 ≠ 0` has explicit on-curve partners
  `(±1/(t*y1), 1/(t*x1))` that make `1 ∓ d*x1*x2*y1*y2 = 0`.
-/

namespace ECDLP.R378

/-- Exact algebraic identities behind Bernstein–Lange completeness:
when `u = d * x1 * x2 * y1 * y2` satisfies `u^2 = 1` on `E_{s^2, d}`,
both `d * (x1 * y1 * (s * x2 + u * y2))^2 = (s * x1 + y1)^2` and
`d * (x1 * y1 * (s * x2 - u * y2))^2 = (s * x1 - y1)^2` hold in any `CommRing`. -/
theorem completeness_square_identities {R : Type*} [CommRing R]
    (a d s x1 y1 x2 y2 : R)
    (ha : a = s ^ 2)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (hu : (d * x1 * x2 * y1 * y2) ^ 2 = 1) :
    let u := d * x1 * x2 * y1 * y2
    (d * (x1 * y1 * (s * x2 + u * y2)) ^ 2 = (s * x1 + y1) ^ 2) ∧
    (d * (x1 * y1 * (s * x2 - u * y2)) ^ 2 = (s * x1 - y1) ^ 2) := by
  dsimp only
  have hP' : s ^ 2 * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2 := by
    rwa [← ha]
  have hQ' : s ^ 2 * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2 := by
    rwa [← ha]
  have hmain : d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) = s ^ 2 * x1 ^ 2 + y1 ^ 2 := by
    rw [hQ', hP']
    linear_combination hu
  constructor
  · calc
      d * (x1 * y1 * (s * x2 + d * x1 * x2 * y1 * y2 * y2)) ^ 2
          = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + (d * x1 * x2 * y1 * y2) ^ 2 * y2 ^ 2)
              + 2 * s * x1 * y1 * (d * x1 * x2 * y1 * y2) ^ 2 := by ring
      _ = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + 1 * y2 ^ 2)
              + 2 * s * x1 * y1 * 1 := by rw [hu]
      _ = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) + 2 * s * x1 * y1 := by ring
      _ = s ^ 2 * x1 ^ 2 + y1 ^ 2 + 2 * s * x1 * y1 := by rw [hmain]
      _ = (s * x1 + y1) ^ 2 := by ring
  · calc
      d * (x1 * y1 * (s * x2 - d * x1 * x2 * y1 * y2 * y2)) ^ 2
          = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + (d * x1 * x2 * y1 * y2) ^ 2 * y2 ^ 2)
              - 2 * s * x1 * y1 * (d * x1 * x2 * y1 * y2) ^ 2 := by ring
      _ = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + 1 * y2 ^ 2)
              - 2 * s * x1 * y1 * 1 := by rw [hu]
      _ = d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) - 2 * s * x1 * y1 := by ring
      _ = s ^ 2 * x1 ^ 2 + y1 ^ 2 - 2 * s * x1 * y1 := by rw [hmain]
      _ = (s * x1 - y1) ^ 2 := by ring

/-- Core lemma: under the Bernstein–Lange hypotheses, `(d * x1 * x2 * y1 * y2)^2 ≠ 1`. -/
theorem twisted_edwards_denom_sq_ne_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a d s x1 y1 x2 y2 : K)
    (ha : a = s ^ 2) (hd : ¬ IsSquare d)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    (d * x1 * x2 * y1 * y2) ^ 2 ≠ 1 := by
  intro hu
  set u : K := d * x1 * x2 * y1 * y2 with hu_def
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hu
    norm_num at hu
  have hx1_ne : x1 ≠ 0 := by
    intro h0
    apply hu_ne
    rw [hu_def, h0]
    ring
  have hy1_ne : y1 ≠ 0 := by
    intro h0
    apply hu_ne
    rw [hu_def, h0]
    ring
  have hy2_ne : y2 ≠ 0 := by
    intro h0
    apply hu_ne
    rw [hu_def, h0]
    ring
  have hids := completeness_square_identities a d s x1 y1 x2 y2 ha hP hQ hu
  by_cases hplus : s * x2 + u * y2 = 0
  · have hminus : s * x2 - u * y2 ≠ 0 := by
      intro hm
      have hdiff : 2 * u * y2 = 0 := by
        linear_combination hplus - hm
      have hprod : 2 * u * y2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hu_ne) hy2_ne
      exact hprod hdiff
    have hv : x1 * y1 * (s * x2 - u * y2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx1_ne hy1_ne) hminus
    apply hd
    refine ⟨(s * x1 - y1) / (x1 * y1 * (s * x2 - u * y2)), ?_⟩
    have hsq : d * (x1 * y1 * (s * x2 - u * y2)) ^ 2 = (s * x1 - y1) ^ 2 := hids.2
    field_simp [hv]
    linear_combination hsq
  · have hv : x1 * y1 * (s * x2 + u * y2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx1_ne hy1_ne) hplus
    apply hd
    refine ⟨(s * x1 + y1) / (x1 * y1 * (s * x2 + u * y2)), ?_⟩
    have hsq : d * (x1 * y1 * (s * x2 + u * y2)) ^ 2 = (s * x1 + y1) ^ 2 := hids.1
    field_simp [hv]
    linear_combination hsq

/-- **T-8694 target theorem `ECDLP.R378.H1` (Bernstein–Lange completeness)**:
over any field `K` with `(2 : K) ≠ 0`, `a = s^2`, and non-square `d`, every
pair of points `(x1, y1), (x2, y2)` on `E_{a, d}(K)` satisfies both
`1 + d * x1 * x2 * y1 * y2 ≠ 0` and `1 - d * x1 * x2 * y1 * y2 ≠ 0`. -/
theorem H1 {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a d s x1 y1 x2 y2 : K)
    (ha : a = s ^ 2) (hd : ¬ IsSquare d)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    (1 + d * x1 * x2 * y1 * y2 ≠ 0) ∧ (1 - d * x1 * x2 * y1 * y2 ≠ 0) := by
  have hsq := twisted_edwards_denom_sq_ne_one h2 a d s x1 y1 x2 y2 ha hd hP hQ
  constructor
  · intro h0
    apply hsq
    have h1 : d * x1 * x2 * y1 * y2 = -1 := by linear_combination h0
    rw [h1]
    ring
  · intro h0
    apply hsq
    have h1 : d * x1 * x2 * y1 * y2 = 1 := by linear_combination -h0
    rw [h1]
    ring

/-- Cleared-denominator curve preservation for unified twisted Edwards addition
over any commutative ring `R`. -/
theorem twisted_edwards_add_cleared_curve {R : Type*} [CommRing R]
    (a d x1 y1 x2 y2 : R)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    let nx := x1 * y2 + y1 * x2
    let ny := y1 * y2 - a * x1 * x2
    let dx := 1 + d * x1 * x2 * y1 * y2
    let dy := 1 - d * x1 * x2 * y1 * y2
    a * nx ^ 2 * dy ^ 2 + ny ^ 2 * dx ^ 2 = dx ^ 2 * dy ^ 2 + d * nx ^ 2 * ny ^ 2 := by
  dsimp only
  set u1 : R := d * x1 ^ 2 * y1 ^ 2
  set u2 : R := d * x2 ^ 2 * y2 ^ 2
  set t : R := d * x1 * x2 * y1 * y2
  have hsum : a * (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2 =
      (1 + u1) * (1 + u2) := by
    calc
      a * (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2
          = (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) := by ring
      _ = (1 + u1) * (1 + u2) := by rw [hP, hQ]
  have hdiff : (y1 * y2 - a * x1 * x2) ^ 2 - a * (x1 * y2 + y1 * x2) ^ 2 =
      (y1 ^ 2 - a * x1 ^ 2) * (y2 ^ 2 - a * x2 ^ 2) - 4 * a * x1 * y1 * x2 * y2 := by
    ring
  have hprod : d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 =
      u1 * (y2 ^ 2 - a * x2 ^ 2) ^ 2 +
      2 * t * (y2 ^ 2 - a * x2 ^ 2) * (y1 ^ 2 - a * x1 ^ 2) +
      u2 * (y1 ^ 2 - a * x1 ^ 2) ^ 2 := by
    dsimp only [u1, u2, t]
    ring
  have ht2 : t ^ 2 = u1 * u2 := by
    dsimp only [u1, u2, t]
    ring
  have hsq1 : (1 + u1) ^ 2 - (y1 ^ 2 - a * x1 ^ 2) ^ 2 = 4 * a * x1 ^ 2 * y1 ^ 2 := by
    rw [← hP]
    ring
  have hsq2 : (1 + u2) ^ 2 - (y2 ^ 2 - a * x2 ^ 2) ^ 2 = 4 * a * x2 ^ 2 * y2 ^ 2 := by
    rw [← hQ]
    ring
  have hcross : u1 * (4 * a * x2 ^ 2 * y2 ^ 2) + u2 * (4 * a * x1 ^ 2 * y1 ^ 2) =
      8 * a * x1 * y1 * x2 * y2 * t := by
    dsimp only [u1, u2, t]
    ring
  apply sub_eq_zero.mp
  calc
    a * (x1 * y2 + y1 * x2) ^ 2 * (1 - t) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2 * (1 + t) ^ 2
        - ((1 + t) ^ 2 * (1 - t) ^ 2 + d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2)
        = (a * (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2) * (1 + t ^ 2)
          + 2 * t * ((y1 * y2 - a * x1 * x2) ^ 2 - a * (x1 * y2 + y1 * x2) ^ 2)
          - (1 - t ^ 2) ^ 2
          - d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by ring
    _ = (1 + u1) * (1 + u2) * (1 + u1 * u2)
          + 2 * t * ((y1 ^ 2 - a * x1 ^ 2) * (y2 ^ 2 - a * x2 ^ 2) - 4 * a * x1 * y1 * x2 * y2)
          - (1 - u1 * u2) ^ 2
          - (u1 * (y2 ^ 2 - a * x2 ^ 2) ^ 2
              + 2 * t * (y2 ^ 2 - a * x2 ^ 2) * (y1 ^ 2 - a * x1 ^ 2)
              + u2 * (y1 ^ 2 - a * x1 ^ 2) ^ 2) := by rw [hsum, hdiff, hprod, ht2]
    _ = u1 * ((1 + u2) ^ 2 - (y2 ^ 2 - a * x2 ^ 2) ^ 2)
          + u2 * ((1 + u1) ^ 2 - (y1 ^ 2 - a * x1 ^ 2) ^ 2)
          - 8 * a * x1 * y1 * x2 * y2 * t := by ring
    _ = u1 * (4 * a * x2 ^ 2 * y2 ^ 2) + u2 * (4 * a * x1 ^ 2 * y1 ^ 2)
          - 8 * a * x1 * y1 * x2 * y2 * t := by rw [hsq1, hsq2]
    _ = 0 := by rw [hcross]; ring

/-- Complete affine closure on `E_{a, d}(K)`: combining `H1` with cleared-denominator
preservation guarantees the unified addition formula is everywhere well-defined
and lands on `E_{a, d}(K)`. -/
theorem twisted_edwards_complete_add_on_curve {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a d s x1 y1 x2 y2 : K)
    (ha : a = s ^ 2) (hd : ¬ IsSquare d)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    let x3 := (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)
    let y3 := (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)
    a * x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2 := by
  dsimp only
  have ⟨hdx, hdy⟩ := H1 h2 a d s x1 y1 x2 y2 ha hd hP hQ
  have hcl := twisted_edwards_add_cleared_curve a d x1 y1 x2 y2 hP hQ
  set nx : K := x1 * y2 + y1 * x2
  set ny : K := y1 * y2 - a * x1 * x2
  set dx : K := 1 + d * x1 * x2 * y1 * y2
  set dy : K := 1 - d * x1 * x2 * y1 * y2
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hdy2 : dy ^ 2 ≠ 0 := pow_ne_zero 2 hdy
  apply mul_right_cancel₀ (mul_ne_zero hdx2 hdy2)
  calc
    (a * (nx / dx) ^ 2 + (ny / dy) ^ 2) * (dx ^ 2 * dy ^ 2)
        = a * nx ^ 2 * dy ^ 2 + ny ^ 2 * dx ^ 2 := by
          rw [div_pow, div_pow]
          field_simp [hdx2, hdy2]
    _ = dx ^ 2 * dy ^ 2 + d * nx ^ 2 * ny ^ 2 := hcl
    _ = (1 + d * (nx / dx) ^ 2 * (ny / dy) ^ 2) * (dx ^ 2 * dy ^ 2) := by
          rw [div_pow, div_pow]
          field_simp [hdx2, hdy2]

/-- Universal square-`d` converse: when `d = t^2` with `t ≠ 0`, every point
`(x1, y1)` on `E_{a, d}(K)` with `x1 ≠ 0` and `y1 ≠ 0` has explicit on-curve
partners `Q_minus = (1/(t*y1), 1/(t*x1))` and `Q_plus = (-1/(t*y1), 1/(t*x1))`
that annihilate `1 - d*x1*x2*y1*y2` and `1 + d*x1*x2*y1*y2` respectively. -/
theorem twisted_edwards_square_d_converse {K : Type*} [Field K]
    (a d t x1 y1 : K)
    (hd : d = t ^ 2) (ht : t ≠ 0) (hx1 : x1 ≠ 0) (hy1 : y1 ≠ 0)
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2) :
    let qmx := (t * y1)⁻¹
    let qmy := (t * x1)⁻¹
    let qpx := -(t * y1)⁻¹
    (a * qmx ^ 2 + qmy ^ 2 = 1 + d * qmx ^ 2 * qmy ^ 2) ∧
    (1 - d * x1 * qmx * y1 * qmy = 0) ∧
    (a * qpx ^ 2 + qmy ^ 2 = 1 + d * qpx ^ 2 * qmy ^ 2) ∧
    (1 + d * x1 * qpx * y1 * qmy = 0) := by
  dsimp only
  have hty : t * y1 ≠ 0 := mul_ne_zero ht hy1
  have htx : t * x1 ≠ 0 := mul_ne_zero ht hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hty, htx]
    rw [hd] at hP ⊢
    linear_combination t ^ 2 * hP
  · rw [hd]
    field_simp [hty, htx]
    ring
  · field_simp [hty, htx]
    rw [hd] at hP ⊢
    linear_combination t ^ 2 * hP
  · rw [hd]
    field_simp [hty, htx]
    ring

end ECDLP.R378
