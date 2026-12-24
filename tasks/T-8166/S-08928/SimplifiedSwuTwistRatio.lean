import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace ECDLP.R355

/-- Projective Simplified SWU twist ratio (`R355.H2`).

For `t = Z * u^2`, `D = a * (t^2 + t)`, and `N1 = -b * (t^2 + t + 1)`,
the cleared-denominator projective curve evaluations agree up to `t^3`,
and the twist ratio itself factors as `Z * (Z * u^3)^2`. The identity is
stated over an arbitrary commutative ring so it holds over every prime
field `F_p` and every projective coordinate ring. -/
theorem H2 {R : Type*} [CommRing R] (a b Z u : R) :
    let t := Z * u ^ 2
    let D := a * (t ^ 2 + t)
    let N1 := -b * (t ^ 2 + t + 1)
    (t * N1) ^ 3 + a * (t * N1) * D ^ 2 + b * D ^ 3 =
        t ^ 3 * (N1 ^ 3 + a * N1 * D ^ 2 + b * D ^ 3) ∧
      t ^ 3 = Z * (Z * u ^ 3) ^ 2 := by
  dsimp only
  constructor <;> ring

/-- If `Z` is a non-square in a field and `u` is nonzero, then `t = Z * u^2`
is a non-square. -/
theorem H2_t_nonsquare {F : Type*} [Field F] {Z u : F} (hu : u ≠ 0)
    (hZ : ¬ IsSquare Z) : ¬ IsSquare (Z * u ^ 2) := by
  intro h
  rcases h with ⟨v, hv⟩
  apply hZ
  have hZeq : Z = v * v / (u * u) := by
    rw [eq_div_iff (mul_ne_zero hu hu)]
    rw [← hv]
    ring
  refine ⟨v / u, ?_⟩
  rw [hZeq]
  field_simp [hu]

/-- Quantity-character consequence of `H2` over any finite field of odd
characteristic: when `Z` is a non-square, `u ≠ 0`, `D ≠ 0`, and the first
branch value `g(x1)` is nonzero, exactly one of `g(x1)` and `g(x2)` is a
quadratic residue (an `IsSquare`). Here `x1 = N1 / D` and `x2 = t * x1`,
and `g(x) = x^3 + a*x + b`. -/
theorem H2_opposite_quadratic
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b Z u : F) (hu : u ≠ 0) (hZ : ¬ IsSquare Z) :
    let t := Z * u ^ 2
    let D := a * (t ^ 2 + t)
    let N1 := -b * (t ^ 2 + t + 1)
    let x1 := N1 / D
    let x2 := t * x1
    D ≠ 0 → x1 ^ 3 + a * x1 + b ≠ 0 →
      ((IsSquare (x1 ^ 3 + a * x1 + b) ∧
          ¬ IsSquare (x2 ^ 3 + a * x2 + b)) ∨
        (¬ IsSquare (x1 ^ 3 + a * x1 + b) ∧
          IsSquare (x2 ^ 3 + a * x2 + b))) := by
  intro t D N1 x1 x2 hD hg1
  have hH : (t * N1) ^ 3 + a * (t * N1) * D ^ 2 + b * D ^ 3 =
      t ^ 3 * (N1 ^ 3 + a * N1 * D ^ 2 + b * D ^ 3) := (H2 a b Z u).1
  have htw : t ^ 3 = Z * (Z * u ^ 3) ^ 2 := (H2 a b Z u).2
  have hZ0 : Z ≠ 0 := by
    intro h
    exact hZ ⟨0, by simp [h]⟩
  have hu3 : Z * u ^ 3 ≠ 0 := mul_ne_zero hZ0 (pow_ne_zero 3 hu)
  have hcharZ : (quadraticChar F) Z = -1 :=
    (quadraticChar_neg_one_iff_not_isSquare).2 hZ
  have hchart3 : (quadraticChar F) (t ^ 3) = -1 := by
    rw [htw]
    rw [map_mul]
    have hsq : (quadraticChar F) ((Z * u ^ 3) ^ 2) = 1 := by
      rw [map_pow]
      have h1 : ((quadraticChar F) (Z * u ^ 3)) ^ 2 = 1 :=
        quadraticChar_sq_one hu3
      simpa using h1
    rw [hcharZ, hsq]
    norm_num
  have ht0 : t ≠ 0 := mul_ne_zero hZ0 (pow_ne_zero 2 hu)
  have hx1 : x1 ^ 3 + a * x1 + b =
      (N1 ^ 3 + a * N1 * D ^ 2 + b * D ^ 3) / D ^ 3 := by
    simp only [x1]
    field_simp [hD]
  have hx2 : x2 ^ 3 + a * x2 + b =
      ((t * N1) ^ 3 + a * (t * N1) * D ^ 2 + b * D ^ 3) / D ^ 3 := by
    simp only [x2, x1]
    field_simp [hD]
  have hcurve : x2 ^ 3 + a * x2 + b =
      t ^ 3 * (x1 ^ 3 + a * x1 + b) := by
    calc
      x2 ^ 3 + a * x2 + b =
          ((t * N1) ^ 3 + a * (t * N1) * D ^ 2 + b * D ^ 3) / D ^ 3 := hx2
      _ = (t ^ 3 * (N1 ^ 3 + a * N1 * D ^ 2 + b * D ^ 3)) / D ^ 3 := by
        rw [hH]
      _ = t ^ 3 * ((N1 ^ 3 + a * N1 * D ^ 2 + b * D ^ 3) / D ^ 3) := by ring
      _ = t ^ 3 * (x1 ^ 3 + a * x1 + b) := by rw [← hx1]
  have hg2 : x2 ^ 3 + a * x2 + b ≠ 0 := by
    rw [hcurve]
    exact mul_ne_zero (pow_ne_zero 3 ht0) hg1
  have hchar_prod : (quadraticChar F) (x2 ^ 3 + a * x2 + b) =
      - ((quadraticChar F) (x1 ^ 3 + a * x1 + b)) := by
    rw [hcurve, map_mul, hchart3]
    ring
  have hd1 : (quadraticChar F) (x1 ^ 3 + a * x1 + b) = 1 ∨
      (quadraticChar F) (x1 ^ 3 + a * x1 + b) = -1 :=
    quadraticChar_dichotomy hg1
  rcases hd1 with h1 | h1
  · left
    refine ⟨(quadraticChar_one_iff_isSquare hg1).1 h1, ?_⟩
    have hchar2 : (quadraticChar F) (x2 ^ 3 + a * x2 + b) = -1 := by
      rw [hchar_prod, h1]
    exact (quadraticChar_neg_one_iff_not_isSquare).1 hchar2
  · right
    refine ⟨(quadraticChar_neg_one_iff_not_isSquare).1 h1, ?_⟩
    have hchar2 : (quadraticChar F) (x2 ^ 3 + a * x2 + b) = 1 := by
      rw [hchar_prod, h1]
      norm_num
    exact (quadraticChar_one_iff_isSquare hg2).1 hchar2

end ECDLP.R355
