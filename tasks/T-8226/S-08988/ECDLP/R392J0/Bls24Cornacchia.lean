import Mathlib.Tactic

namespace ECDLP.R392J0

/-- BLS24 subgroup order polynomial `R_24(z) = Φ_24(z) = z^8 - z^4 + 1`. -/
def R24 {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 8 - z ^ 4 + 1

/-- Cleared BLS24 prime polynomial `P_{24,3}(z) = 3 p(z) = (z - 1)^2 R_24(z) + 3 z`. -/
def P243 {R : Type*} [CommRing R] (z : R) : R :=
  (z - 1) ^ 2 * R24 z + 3 * z

/--
Main theorem `ECDLP.R392J0.H1`: BLS24 (`k = 24, j = 0`) Cornacchia CM norm identity
over `ℤ`.
Proves `4 * P_{24,3}(z) - 3 * (z + 1)^2 = ((z - 1) * (2 * z^4 - 1))^2` for all `z : ℤ`,
certifying `12 * p(z) - 3 * t(z)^2 = (3 * y(z))^2`, i.e. `4 * p(z) - t(z)^2 = 3 * y(z)^2`
with CM discriminant `D = 3` (`j = 0`).
-/
theorem H1 (z : ℤ) :
    4 * P243 z - 3 * (z + 1) ^ 2 = ((z - 1) * (2 * z ^ 4 - 1)) ^ 2 := by
  dsimp only [P243, R24]
  ring

/-- Commutative-ring generalization of `ECDLP.R392J0.H1`. -/
theorem bls24_cornacchia_comm_ring {R : Type*} [CommRing R] (z : R) :
    4 * P243 z - 3 * (z + 1) ^ 2 = ((z - 1) * (2 * z ^ 4 - 1)) ^ 2 := by
  dsimp only [P243, R24]
  ring

/--
Exact integral Cornacchia and $G_1$ order relation for `z = 3 * k + 1`:
for `p = 3 * k^2 * R24 z + z`, `t = z + 1`, `y = k * (2 * z^4 - 1)`, `h1 = 3 * k^2`,
proves `3 * p = P243 z`, `3 * y = (z - 1) * (2 * z^4 - 1)`, `4 * p - t^2 = 3 * y^2`,
and `p + 1 - t = h1 * R24 z`.
-/
theorem bls24_integral_cornacchia (k : ℤ) :
    let z : ℤ := 3 * k + 1
    let r : ℤ := R24 z
    let p : ℤ := 3 * k ^ 2 * r + z
    let t : ℤ := z + 1
    let y : ℤ := k * (2 * z ^ 4 - 1)
    let h1 : ℤ := 3 * k ^ 2
    3 * p = P243 z ∧
    3 * y = (z - 1) * (2 * z ^ 4 - 1) ∧
    4 * p - t ^ 2 = 3 * y ^ 2 ∧
    p + 1 - t = h1 * r := by
  dsimp only [P243, R24]
  exact ⟨by ring, by ring, by ring, by ring⟩

/--
BLS24 embedding-degree-24 cyclotomic divisibility and easy-part factorization:
for `r = z^8 - z^4 + 1` and `p = z + q * r`, proves `r ∣ (p^8 - p^4 + 1)` and
`p^24 - 1 = (p^12 - 1) * (p^4 + 1) * (p^8 - p^4 + 1)`.
-/
theorem bls24_phi24_easy_part (z q : ℤ) :
    let r : ℤ := R24 z
    let p : ℤ := z + q * r
    r ∣ (p ^ 8 - p ^ 4 + 1) ∧
    p ^ 24 - 1 = (p ^ 12 - 1) * (p ^ 4 + 1) * (p ^ 8 - p ^ 4 + 1) := by
  intro r p
  constructor
  · have hmod : p ≡ z [ZMOD r] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      dsimp only [p]
      ring
    have h8 : p ^ 8 ≡ z ^ 8 [ZMOD r] := hmod.pow 8
    have h4 : p ^ 4 ≡ z ^ 4 [ZMOD r] := hmod.pow 4
    have hdiff : p ^ 8 - p ^ 4 + 1 ≡ z ^ 8 - z ^ 4 + 1 [ZMOD r] :=
      (h8.sub h4).add (Int.ModEq.refl 1)
    have hzero : z ^ 8 - z ^ 4 + 1 ≡ 0 [ZMOD r] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_refl r
    exact Int.modEq_zero_iff_dvd.mp (hdiff.trans hzero)
  · ring

end ECDLP.R392J0
