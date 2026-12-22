import Mathlib.Tactic

/-!
# Involute, Epicycloid, Tautochrone, Brachistochrone, and Johnson Counter

Five classical-curve, variational-mechanics, and digital-logic theorems:
1. Circle involute distance squared r^2 = a^2 * (1 + t^2).
2. Epicycloid radial bounds R^2 <= r^2 <= (R + 2*r)^2.
3. Tautochrone amplitude-independent oscillation energy normalization.
4. 3-bit Johnson twisted-ring counter period 6 = 2 * 3.
5. Brachistochrone cycloid Snell-law ratio sin^2 / y = 1 / (2*a).
-/

namespace InvoluteEpicycloidTautochroneJohnson

/-- Circle involute radius squared equals a^2 * (1 + t^2). -/
theorem involute_dist_sq {K : Type*} [CommRing K] (a t c s : K) (hu : c ^ 2 + s ^ 2 = 1) :
    (a * (c + t * s)) ^ 2 + (a * (s - t * c)) ^ 2 = a ^ 2 * (1 + t ^ 2) := by
  calc (a * (c + t * s)) ^ 2 + (a * (s - t * c)) ^ 2
      = a ^ 2 * (1 + t ^ 2) * (c ^ 2 + s ^ 2) := by ring
    _ = a ^ 2 * (1 + t ^ 2) * 1 := by rw [hu]
    _ = a ^ 2 * (1 + t ^ 2) := by ring

/-- Epicycloid squared distance stays between R^2 and (R + 2*r)^2. -/
theorem epicycloid_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (R r c : K) (hR : 0 ≤ R) (hr : 0 ≤ r) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    R ^ 2 ≤ (R + r) ^ 2 + r ^ 2 - 2 * r * (R + r) * c ∧
    (R + r) ^ 2 + r ^ 2 - 2 * r * (R + r) * c ≤ (R + 2 * r) ^ 2 := by
  have hp : 0 ≤ 2 * r * (R + r) := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- Tautochrone harmonic-oscillator period independence of amplitude A. -/
theorem tautochrone_norm {K : Type*} [Field K] (A k x xd : K)
    (hA : A ≠ 0) (hE : xd ^ 2 + k * x ^ 2 = k * A ^ 2) :
    (xd / A) ^ 2 + k * (x / A) ^ 2 = k := by
  field_simp [hA]
  linear_combination hE

/-- 3-bit Johnson twisted-ring counter cycles through period 6. -/
def jStep (s : Bool × Bool × Bool) : Bool × Bool × Bool := (!s.2.2, s.1, s.2.1)

theorem johnson_period_six :
    jStep^[6] (false, false, false) = (false, false, false) ∧
    jStep^[3] (false, false, false) = (true, true, true) ∧
    jStep^[1] (false, false, false) ≠ (false, false, false) := by
  decide

/-- Brachistochrone Snell-law invariant sin^2(theta) / y = 1 / (2*a). -/
theorem brachistochrone_invariant {K : Type*} [Field K] [CharZero K]
    (a sinSq c : K) (ha : a ≠ 0) (h1c : 1 - c ≠ 0) (hsin : sinSq = (1 - c) / 2) :
    sinSq / (a * (1 - c)) = 1 / (2 * a) := by
  rw [hsin]
  field_simp [ha, h1c]

end InvoluteEpicycloidTautochroneJohnson
