import Mathlib.Tactic

/-!
# Witch of Agnesi, Cissoid of Diocles, Limacon, Lissajous, and Superellipse

Five classical algebraic-curve theorems:
1. Witch of Agnesi bounds (0, 2*a] and peak at x = 0.
2. Cissoid of Diocles rational parameterization y^2*(2*a - x) = x^3.
3. Limacon polar radius bounds [b - a, b + a].
4. Lissajous 2:1 figure-eight implicit equation y^2 = 4*x^2*(1 - x^2).
5. Quartic superellipse x^4 + y^4 = 1 circle bound (x^2 + y^2)^2 <= 2.
-/

namespace WitchAgnesiCissoidLimaconLissajous

/-- Witch of Agnesi lies in (0, 2*a] and peaks at 2*a at x = 0. -/
theorem witch_agnesi_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x : K) (ha : 0 < a) :
    0 < 8 * a ^ 3 / (x ^ 2 + 4 * a ^ 2) ∧
    8 * a ^ 3 / (x ^ 2 + 4 * a ^ 2) ≤ 2 * a ∧
    8 * a ^ 3 / ((0 : K) ^ 2 + 4 * a ^ 2) = 2 * a := by
  have hd : 0 < x ^ 2 + 4 * a ^ 2 := by positivity
  refine ⟨div_pos (by positivity) hd, ?_, ?_⟩
  · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg x]
  · field_simp [ha.ne']; ring

/-- Cissoid of Diocles cubic parameterization. -/
theorem cissoid_param {K : Type*} [Field K] (a t : K) (ht : 1 + t ^ 2 ≠ 0) :
    (2 * a * t ^ 3 / (1 + t ^ 2)) ^ 2 * (2 * a - 2 * a * t ^ 2 / (1 + t ^ 2)) =
      (2 * a * t ^ 2 / (1 + t ^ 2)) ^ 3 := by
  field_simp [ht]
  ring

/-- Limacon polar radius stays in [b - a, b + a]. -/
theorem limacon_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    b - a ≤ b + a * c ∧ b + a * c ≤ b + a :=
  ⟨by nlinarith, by nlinarith⟩

/-- Lissajous 2:1 figure-eight satisfies y^2 = 4*x^2*(1 - x^2). -/
theorem lissajous_21 {K : Type*} [CommRing K] (c s : K) (hu : c ^ 2 + s ^ 2 = 1) :
    (2 * s * c) ^ 2 = 4 * s ^ 2 * (1 - s ^ 2) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination hu
  calc (2 * s * c) ^ 2 = 4 * s ^ 2 * c ^ 2 := by ring
    _ = 4 * s ^ 2 * (1 - s ^ 2) := by rw [hc2]

/-- Quartic superellipse lies inside the squared disk of radius sqrt(2). -/
theorem superellipse_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (h : x ^ 4 + y ^ 4 = 1) :
    (x ^ 2 + y ^ 2) ^ 2 ≤ 2 := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

end WitchAgnesiCissoidLimaconLissajous
