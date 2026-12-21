import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29F_1

/-- Universal `BLS9` (`k = 9, j = 0`, odd embedding degree) `F_{p^3}` Cubic Cornacchia Norm &
    Cubic-Twist `G_2` Subgroup Divisibility Theorem over ANY `CommRing R`. -/
theorem universal_bls9_fp3_cubic_twist_g2 {R : Type*} [CommRing R] (u : R) :
    let r9 := u ^ 6 + u ^ 3 + 1
    let p9 := (u - 1) ^ 2 * r9 + 3 * u
    let t := u + 1
    let y9 := (u - 1) * (2 * u ^ 3 + 1)
    let t3s := 3 * t * (3 * t ^ 2 - 3 * p9)
    let y3s := y9 * (3 * t ^ 2 - p9)
    (12 * p9 ^ 3 = t3s ^ 2 + 3 * y3s ^ 2) ∧
    (r9 ∣ (2 * (p9 ^ 3 + 27) + 3 * (t3s + 3 * y3s))) := by
  dsimp only
  set r9 := u ^ 6 + u ^ 3 + 1
  set A := (u - 1) ^ 2
  set p9 := A * r9 + 3 * u
  set t := u + 1
  set y9 := (u - 1) * (2 * u ^ 3 + 1)
  have hcm1 : 4 * p9 = 3 * t ^ 2 + y9 ^ 2 := by
    dsimp only [p9, A, r9, t, y9]; ring
  have hcm3 : 12 * p9 ^ 3 = (3 * t * (3 * t ^ 2 - 3 * p9)) ^ 2 + 3 * (y9 * (3 * t ^ 2 - p9)) ^ 2 := by
    have hy2 : y9 ^ 2 = 4 * p9 - 3 * t ^ 2 := by
      calc y9 ^ 2 = (3 * t ^ 2 + y9 ^ 2) - 3 * t ^ 2 := by ring
        _ = 4 * p9 - 3 * t ^ 2 := by rw [← hcm1]
    symm
    calc (3 * t * (3 * t ^ 2 - 3 * p9)) ^ 2 + 3 * (y9 * (3 * t ^ 2 - p9)) ^ 2
        = 81 * t ^ 2 * (t ^ 2 - p9) ^ 2 + 3 * y9 ^ 2 * (3 * t ^ 2 - p9) ^ 2 := by ring
      _ = 81 * t ^ 2 * (t ^ 2 - p9) ^ 2 + 3 * (4 * p9 - 3 * t ^ 2) * (3 * t ^ 2 - p9) ^ 2 := by rw [hy2]
      _ = 12 * p9 ^ 3 := by ring
  refine ⟨hcm3, ?_⟩
  have hP : p9 = A * r9 + 3 * u := rfl
  have hrem : 2 * ((3 * u) ^ 3 + 27) + 3 * (3 * t * (3 * t ^ 2 - 3 * (3 * u)) + 3 * (y9 * (3 * t ^ 2 - 3 * u))) =
      54 * r9 := by
    dsimp only [t, y9, r9]; ring
  refine ⟨2 * A ^ 3 * r9 ^ 2 + 18 * A ^ 2 * u * r9 + 54 * A * u ^ 2 - 27 * A * t - 9 * A * y9 + 54, ?_⟩
  calc 2 * (p9 ^ 3 + 27) + 3 * (3 * t * (3 * t ^ 2 - 3 * p9) + 3 * (y9 * (3 * t ^ 2 - p9)))
      = 2 * ((A * r9 + 3 * u) ^ 3 + 27) +
        3 * (3 * t * (3 * t ^ 2 - 3 * (A * r9 + 3 * u)) + 3 * (y9 * (3 * t ^ 2 - (A * r9 + 3 * u)))) := by
          rw [hP]
    _ = r9 * (2 * A ^ 3 * r9 ^ 2 + 18 * A ^ 2 * u * r9 + 54 * A * u ^ 2 - 27 * A * t - 9 * A * y9) +
        (2 * ((3 * u) ^ 3 + 27) + 3 * (3 * t * (3 * t ^ 2 - 3 * (3 * u)) + 3 * (y9 * (3 * t ^ 2 - 3 * u)))) := by ring
    _ = r9 * (2 * A ^ 3 * r9 ^ 2 + 18 * A ^ 2 * u * r9 + 54 * A * u ^ 2 - 27 * A * t - 9 * A * y9) +
        54 * r9 := by rw [hrem]
    _ = r9 * (2 * A ^ 3 * r9 ^ 2 + 18 * A ^ 2 * u * r9 + 54 * A * u ^ 2 - 27 * A * t - 9 * A * y9 + 54) := by ring

end B29F_1
