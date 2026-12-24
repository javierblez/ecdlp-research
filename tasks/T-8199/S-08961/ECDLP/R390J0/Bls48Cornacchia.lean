import Mathlib.Tactic

namespace ECDLP.R390J0

/-- BLS48 subgroup-order polynomial `R_{48}(z) = Φ_{48}(z) = z^16 - z^8 + 1`. -/
def bls48R (z : Int) : Int :=
  z ^ 16 - z ^ 8 + 1

/-- Cleared-denominator BLS48 field prime polynomial `P_{48,3}(z) = 3 * p(z)`. -/
def bls48P3 (z : Int) : Int :=
  (z - 1) ^ 2 * bls48R z + 3 * z

/--
Main theorem `ECDLP.R390J0.H1`: Exact BLS48 ($k = 48, j = 0, D = 3$) Cornacchia CM
discriminant identity `4 * P_{48,3}(z) - 3 * (z + 1)^2 = ((z - 1) * (2 * z^8 - 1))^2`
for all `z : Int`.
-/
theorem H1 (z : Int) :
    4 * bls48P3 z - 3 * (z + 1) ^ 2 = ((z - 1) * (2 * z ^ 8 - 1)) ^ 2 := by
  unfold bls48P3 bls48R
  ring

/--
Generic `CommRing` version of `H1`.
-/
theorem H1_comm_ring {A : Type*} [CommRing A] (z : A) :
    4 * ((z - 1) ^ 2 * (z ^ 16 - z ^ 8 + 1) + 3 * z) - 3 * (z + 1) ^ 2 =
      ((z - 1) * (2 * z ^ 8 - 1)) ^ 2 := by
  ring

/--
Integral Cornacchia CM norm reduction:
whenever `3 * p = P_{48,3}(z)`, `t = z + 1`, and `3 * y = (z - 1) * (2 * z^8 - 1)`,
we have `4 * p - t^2 = 3 * y^2` (equivalently `4 * p = t^2 + 3 * y^2`), certifying
CM discriminant `-3` (`j = 0`).
-/
theorem bls48_cornacchia_integral (z p t y : Int)
    (hp : 3 * p = bls48P3 z)
    (ht : t = z + 1)
    (hy : 3 * y = (z - 1) * (2 * z ^ 8 - 1)) :
    4 * p - t ^ 2 = 3 * y ^ 2 ∧ 4 * p = t ^ 2 + 3 * y ^ 2 := by
  have h3 : 3 * (4 * p - t ^ 2) = 3 * (3 * y ^ 2) := by
    have h1 := H1 z
    linear_combination 4 * hp - 3 * (t + z + 1) * ht + h1 - (3 * y + (z - 1) * (2 * z ^ 8 - 1)) * hy
  have hsub : 4 * p - t ^ 2 = 3 * y ^ 2 := by linarith
  exact ⟨hsub, by linarith⟩

/--
Exact integrality and closed-form Cornacchia norm, `G1` cofactor, and `j = 0` CM
congruences for every `z = 3 * k + 1` (`z ≡ 1 mod 3`):
1. `3 ∣ P_{48,3}(z)` and `3 ∣ (z - 1) * (2 * z^8 - 1)`;
2. With `p = 3 * k^2 * R_{48}(z) + z`, `t = z + 1`, `r = R_{48}(z)`, `y = k * (2 * z^8 - 1)`:
   `4 * p = t^2 + 3 * y^2`, `p + 1 - t = (3 * k^2) * r`, `3 ∣ (p - 1)`, and `3 ∣ (r - 1)`.
-/
theorem bls48_param_mod3 (k : Int) :
    let z := 3 * k + 1
    let r := bls48R z
    let p := 3 * k ^ 2 * r + z
    let t := z + 1
    let y := k * (2 * z ^ 8 - 1)
    3 * p = bls48P3 z ∧
    3 * y = (z - 1) * (2 * z ^ 8 - 1) ∧
    4 * p = t ^ 2 + 3 * y ^ 2 ∧
    p + 1 - t = (3 * k ^ 2) * r ∧
    3 ∣ (p - 1) ∧
    3 ∣ (r - 1) := by
  intro z r p t y
  have hp : 3 * p = bls48P3 z := by
    dsimp only [p, r, z]
    unfold bls48P3 bls48R
    ring
  have hy : 3 * y = (z - 1) * (2 * z ^ 8 - 1) := by
    dsimp only [y, z]
    ring
  have hcorn := (bls48_cornacchia_integral z p t y hp rfl hy).2
  have hord : p + 1 - t = (3 * k ^ 2) * r := by
    dsimp only [p, t]
    ring
  have hp3 : 3 ∣ (p - 1) := by
    refine ⟨k ^ 2 * r + k, ?_⟩
    dsimp only [p, z]
    ring
  have hr3 : 3 ∣ (r - 1) := by
    refine ⟨k * z ^ 8 * (z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1), ?_⟩
    dsimp only [r, z]
    unfold bls48R
    ring
  exact ⟨hp, hy, hcorn, hord, hp3, hr3⟩

end ECDLP.R390J0
