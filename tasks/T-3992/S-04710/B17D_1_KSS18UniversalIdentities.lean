import Mathlib.Tactic.Ring

namespace B17D_1

def P21 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 + 5 * u ^ 7 + 7 * u ^ 6 + 37 * u ^ 5 + 188 * u ^ 4 + 259 * u ^ 3 + 343 * u ^ 2 + 1763 * u + 2401

def T7 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 4 + 16 * u + 7

def Y21 {R : Type*} [CommRing R] (u : R) : R :=
  5 * u ^ 4 + 14 * u ^ 3 + 94 * u + 259

def R343 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 6 + 37 * u ^ 3 + 343

/-- Universal Kachisa-Schaefer-Scott `KSS18` (`k = 18, j = 0, D = 3`) polynomial identities over ANY `CommRing R`:
    1. Exact Cornacchia CM norm `4*p = t^2 + 3*y^2` in cleared-denominator form `28*P21 = 3*T7^2 + Y21^2`.
    2. Exact group-order cofactor `21*(p + 1 - t) = (u^2 + 5u + 7) * (343*r)`.
    3. Exact `k = 18` cyclotomic divisibility `R343 ∣ ((T7 - 7)^6 - 343*(T7 - 7)^3 + 343^2)`
       (since `7*p ≡ T7 - 7 (mod R343)`, certifying `r ∣ Φ_18(p) = p^6 - p^3 + 1`). -/
theorem kss18_universal_identities {R : Type*} [CommRing R] (u : R) :
    (28 * P21 u = 3 * (T7 u) ^ 2 + (Y21 u) ^ 2) ∧
    (P21 u + 21 - 3 * T7 u = (u ^ 2 + 5 * u + 7) * R343 u) ∧
    ((u ^ 4 + 16 * u) ^ 6 - 343 * (u ^ 4 + 16 * u) ^ 3 + 343 ^ 2 =
      R343 u * (u ^ 18 + 59 * u ^ 15 + 1314 * u ^ 12 + 13065 * u ^ 9 +
        48590 * u ^ 6 - 4133 * u ^ 3 + 343)) := by
  unfold P21 T7 Y21 R343
  exact ⟨by ring, by ring, by ring⟩

end B17D_1
