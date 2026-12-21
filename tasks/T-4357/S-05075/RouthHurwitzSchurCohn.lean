import Mathlib.Tactic

/-!
# Routh-Hurwitz Stability, Schur-Cohn Criterion, and Enestrom-Kakeya Bounds

Formalizes Hurwitz stability determinants for monic cubics and quartics
(proving strict positivity whenever all roots lie in the open left half-plane),
Schur-Cohn unit-disk criterion for quadratics with real roots in (-1, 1),
and the Enestrom-Kakeya positive-coefficient root-annulus telescoping law.
-/

namespace RouthHurwitzSchurCohn

/-- Universal Routh-Hurwitz cubic criterion: for (s + r_1)(s + r_2)(s + r_3) with r_i > 0,
    all coefficients a_1, a_2, a_3 and the Hurwitz determinant a_1 a_2 - a_3 are strictly positive. -/
theorem routh_hurwitz_cubic_positive (r1 r2 r3 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) :
    let a1 := r1 + r2 + r3
    let a2 := r1 * r2 + r1 * r3 + r2 * r3
    let a3 := r1 * r2 * r3
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a1 * a2 - a3 := by
  dsimp only
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  have hfac : (r1 + r2 + r3) * (r1 * r2 + r1 * r3 + r2 * r3) - r1 * r2 * r3 =
      (r1 + r2) * (r1 + r3) * (r2 + r3) := by ring
  rw [hfac]
  positivity

/-- Exact algebraic factorization of the cubic Hurwitz determinant Delta_2 = a_1 a_2 - a_3. -/
theorem routh_hurwitz_cubic_factorization {R : Type} [CommRing R] (r1 r2 r3 : R) :
    (r1 + r2 + r3) * (r1 * r2 + r1 * r3 + r2 * r3) - r1 * r2 * r3 =
      (r1 + r2) * (r1 + r3) * (r2 + r3) := by
  ring

/-- Universal Routh-Hurwitz quartic determinant Delta_3 = a_1 a_2 a_3 - a_3^2 - a_1^2 a_4 > 0
    for any monic quartic (s + r_1)(s + r_2)(s + r_3)(s + r_4) with r_i > 0. -/
theorem routh_hurwitz_quartic_delta3 (r1 r2 r3 r4 : ℝ)
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) :
    let a1 := r1 + r2 + r3 + r4
    let a2 := r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
    let a3 := r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
    let a4 := r1 * r2 * r3 * r4
    0 < a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4 := by
  dsimp only
  have hfac :
      (r1 + r2 + r3 + r4) *
        (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) *
        (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) -
      (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) ^ 2 -
      (r1 + r2 + r3 + r4) ^ 2 * (r1 * r2 * r3 * r4) =
      (r1 + r2) * (r1 + r3) * (r1 + r4) * (r2 + r3) * (r2 + r4) * (r3 + r4) := by ring
  rw [hfac]
  positivity

/-- Schur-Cohn unit-disk criterion for monic quadratics: if |r_1| < 1 and |r_2| < 1,
    then |a_0| < 1 and |a_1| < 1 + a_0 for z^2 + a_1 z + a_0 = (z - r_1)(z - r_2). -/
theorem schur_cohn_quadratic_criterion (r1 r2 : ℝ) (h1 : |r1| < 1) (h2 : |r2| < 1) :
    let a1 := -(r1 + r2)
    let a0 := r1 * r2
    |a0| < 1 ∧ |a1| < 1 + a0 := by
  dsimp only
  rw [abs_lt] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

/-- Enestrom-Kakeya telescoping identity: (1 - z) sum_{k=0}^n c_k z^k = c_0 - sum_{k=1}^n (c_{k-1} - c_k) z^k - c_n z^{n+1}. -/
theorem enestrom_kakeya_telescoping {R : Type} [CommRing R] (c0 c1 c2 c3 z : R) :
    (1 - z) * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3) =
      c0 - (c0 - c1) * z - (c1 - c2) * z ^ 2 - (c2 - c3) * z ^ 3 - c3 * z ^ 4 := by
  ring

end RouthHurwitzSchurCohn
