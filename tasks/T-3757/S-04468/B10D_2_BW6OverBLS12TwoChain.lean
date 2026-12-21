import Mathlib.Tactic.Ring

namespace B10D_2

/-- `3 * p_BLS12(u)` polynomial (`r_BW6(u) = p_BLS12(u) = R3(u) / 3` for `u ≡ 1 mod 3`). -/
def bls12Prime3 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 6 - 2 * u ^ 5 + 2 * u ^ 3 + u + 1

/-- Universal `BW6` outer-curve Frobenius trace polynomial wrapping `BLS12`. -/
def bw6Trace {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3

/-- Exact cofactor polynomial `q(u) = Φ_6(t(u) - 1) / (3 * p_BLS12(u))`. -/
def bw6Cofactor {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3

/-- Universal polynomial identities for the `BW6`-over-`BLS12` recursive `j = 0` pairing 2-chain
    over any `CommRing R`: `Φ_6(t - 1) = R3(u) * q(u)` and `3*(t - 2)^2 + t^2 = 4*R3(u)*q(u)`. -/
theorem bw6_over_bls12_poly_identities {R : Type*} [CommRing R] (u : R) :
    ((bw6Trace u - 1) ^ 2 - (bw6Trace u - 1) + 1 = bls12Prime3 u * bw6Cofactor u) ∧
    (3 * (bw6Trace u - 2) ^ 2 + (bw6Trace u) ^ 2 = 4 * bls12Prime3 u * bw6Cofactor u) := by
  unfold bw6Trace bls12Prime3 bw6Cofactor
  exact ⟨by ring, by ring⟩

/-- Universal integer 2-chain divisibility theorem: for EVERY `u : ℤ`, `3 ∣ bw6Trace u`, and
    whenever `bls12Prime3 u = 3 * r` (so `r = p_BLS12(u)`), EVERY member `y = bw6Trace u / 3 + k * r`
    satisfies both `r ∣ ((t - 2)^2 + 3*y^2)` (exact `BW6` group-order divisibility `r ∣ #E_BW6`)
    and `r ∣ Φ_6(t - 1)` (exact `k = 6` embedding degree). -/
theorem bw6_over_bls12_universal_2chain (u r k : ℤ) (hr : bls12Prime3 u = 3 * r) :
    3 ∣ bw6Trace u ∧
    r ∣ ((bw6Trace u - 1) ^ 2 - (bw6Trace u - 1) + 1) ∧
    ∀ y0 : ℤ, 3 * y0 = bw6Trace u →
      r ∣ ((bw6Trace u - 2) ^ 2 + 3 * (y0 + k * r) ^ 2) := by
  have hdiv3 : 3 ∣ bw6Trace u := by
    unfold bw6Trace
    set q := u / 3
    have hrem : u = 3 * q ∨ u = 3 * q + 1 ∨ u = 3 * q + 2 := by omega
    rcases hrem with h0 | h1 | h2
    · rw [h0]
      exact ⟨81 * q ^ 5 - 81 * q ^ 4 + 27 * q ^ 3 - q + 1, by ring⟩
    · rw [h1]
      exact ⟨81 * q ^ 5 + 54 * q ^ 4 + 9 * q ^ 3 + 3 * q ^ 2 + q + 1, by ring⟩
    · rw [h2]
      exact ⟨81 * q ^ 5 + 189 * q ^ 4 + 171 * q ^ 3 + 78 * q ^ 2 + 19 * q + 3, by ring⟩
  have hpoly := bw6_over_bls12_poly_identities u
  refine ⟨hdiv3, ?_, ?_⟩
  · refine ⟨3 * bw6Cofactor u, ?_⟩
    rw [hpoly.1, hr]; ring
  · intro y0 hy0
    have hbase : (bw6Trace u - 2) ^ 2 + 3 * y0 ^ 2 = 4 * r * bw6Cofactor u := by
      have h3 : 3 * ((bw6Trace u - 2) ^ 2 + 3 * y0 ^ 2) = 3 * (4 * r * bw6Cofactor u) := by
        calc 3 * ((bw6Trace u - 2) ^ 2 + 3 * y0 ^ 2)
            = 3 * (bw6Trace u - 2) ^ 2 + (3 * y0) ^ 2 := by ring
          _ = 3 * (bw6Trace u - 2) ^ 2 + (bw6Trace u) ^ 2 := by rw [hy0]
          _ = 4 * bls12Prime3 u * bw6Cofactor u := hpoly.2
          _ = 4 * (3 * r) * bw6Cofactor u := by rw [hr]
          _ = 3 * (4 * r * bw6Cofactor u) := by ring
      omega
    refine ⟨4 * bw6Cofactor u + 6 * y0 * k + 3 * k ^ 2 * r, ?_⟩
    calc (bw6Trace u - 2) ^ 2 + 3 * (y0 + k * r) ^ 2
        = ((bw6Trace u - 2) ^ 2 + 3 * y0 ^ 2) + r * (6 * y0 * k + 3 * k ^ 2 * r) := by ring
      _ = 4 * r * bw6Cofactor u + r * (6 * y0 * k + 3 * k ^ 2 * r) := by rw [hbase]
      _ = r * (4 * bw6Cofactor u + 6 * y0 * k + 3 * k ^ 2 * r) := by ring

end B10D_2
