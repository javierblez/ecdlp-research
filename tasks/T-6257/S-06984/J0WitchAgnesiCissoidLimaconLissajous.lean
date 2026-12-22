import Mathlib.Tactic

/-!
# Witch of Agnesi, Cissoid of Diocles, Limacon, Lissajous, and Superellipse

Five classical algebraic-curve and parametric-geometry theorems:
1. Witch of Agnesi y = 8*a^3 / (x^2 + 4*a^2) bounds (0, 2*a] and peak at x = 0.
2. Cissoid of Diocles cubic y^2*(2*a - x) = x^3 rational parameterization.
3. Limacon polar radius r = b + a*c bounds [b - a, b + a].
4. Lissajous 2:1 figure-eight curve x = s, y = 2*s*c obeys y^2 = 4*x^2*(1 - x^2).
5. Superellipse (Lame curve) unit-diamond vs circle inclusion.
-/

namespace J0WitchAgnesiCissoidLimaconLissajous

/-- Witch of Agnesi curve lies in (0, 2*a] and achieves its global maximum 2*a at x = 0. -/
theorem witch_of_agnesi_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x : K) (ha : 0 < a) :
    let y := 8 * a ^ 3 / (x ^ 2 + 4 * a ^ 2)
    0 < y ∧ y ≤ 2 * a ∧ 8 * a ^ 3 / ((0 : K) ^ 2 + 4 * a ^ 2) = 2 * a := by
  dsimp only
  have hden : 0 < x ^ 2 + 4 * a ^ 2 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_, ?_⟩
  · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg x]
  · field_simp [ha.ne']; ring

/-- Cissoid of Diocles rational parameterization satisfies y^2 * (2*a - x) = x^3 identically. -/
theorem cissoid_of_diocles_param {K : Type*} [Field K] (a t : K) (ht : 1 + t ^ 2 ≠ 0) :
    let x := 2 * a * t ^ 2 / (1 + t ^ 2)
    let y := 2 * a * t ^ 3 / (1 + t ^ 2)
    y ^ 2 * (2 * a - x) = x ^ 3 := by
  dsimp only
  field_simp [ht]
  ring

/-- Limacon polar radius r = b + a*c lies in [b - a, b + a] for a >= 0 and -1 <= c <= 1. -/
theorem limacon_radius_bounds {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    b - a ≤ b + a * c ∧ b + a * c ≤ b + a :=
  ⟨by nlinarith, by nlinarith⟩

/-- Lissajous 2:1 (figure-eight / lemniscate of Gerono) satisfies y^2 = 4*x^2*(1 - x^2). -/
theorem lissajous_figure_eight {K : Type*} [CommRing K] (c s : K) (hu : c ^ 2 + s ^ 2 = 1) :
    let x := s
    let y := 2 * s * c
    y ^ 2 = 4 * x ^ 2 * (1 - x ^ 2) := by
  dsimp only
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination hu
  calc (2 * s * c) ^ 2 = 4 * s ^ 2 * c ^ 2 := by ring
    _ = 4 * s ^ 2 * (1 - s ^ 2) := by rw [hc2]

/-- Quartic superellipse x^4 + y^4 = 1 lies inside the Euclidean circle x^2 + y^2 <= sqrt(2) (squared). -/
theorem superellipse_quartic_circle_bound {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y : K) (h : x ^ 4 + y ^ 4 = 1) :
    (x ^ 2 + y ^ 2) ^ 2 ≤ 2 := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

end J0WitchAgnesiCissoidLimaconLissajous
