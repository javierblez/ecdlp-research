import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B28B_2

/-- Universal `BLS18` (`k = 18, j = 0`) `F_{p^3}` `G_2` Sextic-Twist Subgroup Divisibility &
    Universal `BLS6` (`k = 6, j = 0`) `F_p` `G_2` Exact Cofactor Theorem over ANY `CommRing R`. -/
theorem universal_bls18_fp3_and_bls6_fp_g2 {R : Type*} [CommRing R] (u : R) :
    let r18 := u ^ 6 - u ^ 3 + 1
    let p18 := (u - 1) ^ 2 * r18 + 3 * u
    let t := u + 1
    let y18 := (u - 1) * (2 * u ^ 3 - 1)
    let t3s := 3 * t * (3 * t ^ 2 - 3 * p18)
    let y3s := y18 * (3 * t ^ 2 - p18)
    let r6 := u ^ 2 - u + 1
    let p6 := (u - 1) ^ 2 * r6 + 3 * u
    let y6 := (u - 1) * (2 * u - 1)
    (12 * p18 ^ 3 = t3s ^ 2 + 3 * y3s ^ 2) ∧
    (r18 ∣ (2 * (p18 ^ 3 + 27) - 3 * (t3s - 3 * y3s))) ∧
    (2 * (p6 + 3) - (3 * t - 3 * y6) = 2 * (u ^ 2 - 2 * u + 4) * r6) := by
  dsimp only
  set r18 := u ^ 6 - u ^ 3 + 1
  set A := (u - 1) ^ 2
  set p18 := A * r18 + 3 * u
  set t := u + 1
  set y18 := (u - 1) * (2 * u ^ 3 - 1)
  have hcm1 : 4 * p18 = 3 * t ^ 2 + y18 ^ 2 := by
    dsimp only [p18, A, r18, t, y18]; ring
  have hcm3 : 12 * p18 ^ 3 = (3 * t * (3 * t ^ 2 - 3 * p18)) ^ 2 + 3 * (y18 * (3 * t ^ 2 - p18)) ^ 2 := by
    have hy2 : y18 ^ 2 = 4 * p18 - 3 * t ^ 2 := by
      calc y18 ^ 2 = (3 * t ^ 2 + y18 ^ 2) - 3 * t ^ 2 := by ring
        _ = 4 * p18 - 3 * t ^ 2 := by rw [← hcm1]
    symm
    calc (3 * t * (3 * t ^ 2 - 3 * p18)) ^ 2 + 3 * (y18 * (3 * t ^ 2 - p18)) ^ 2
        = 81 * t ^ 2 * (t ^ 2 - p18) ^ 2 + 3 * y18 ^ 2 * (3 * t ^ 2 - p18) ^ 2 := by ring
      _ = 81 * t ^ 2 * (t ^ 2 - p18) ^ 2 + 3 * (4 * p18 - 3 * t ^ 2) * (3 * t ^ 2 - p18) ^ 2 := by rw [hy2]
      _ = 12 * p18 ^ 3 := by ring
  refine ⟨hcm3, ?_, by ring⟩
  have hP : p18 = A * r18 + 3 * u := rfl
  have hrem : 2 * ((3 * u) ^ 3 + 27) - 3 * (3 * t * (3 * t ^ 2 - 3 * (3 * u)) - 3 * (y18 * (3 * t ^ 2 - 3 * u))) =
      54 * r18 := by
    dsimp only [t, y18, r18]; ring
  refine ⟨2 * A ^ 3 * r18 ^ 2 + 18 * A ^ 2 * u * r18 + 54 * A * u ^ 2 + 27 * A * t - 9 * A * y18 + 54, ?_⟩
  calc 2 * (p18 ^ 3 + 27) - 3 * (3 * t * (3 * t ^ 2 - 3 * p18) - 3 * (y18 * (3 * t ^ 2 - p18)))
      = 2 * ((A * r18 + 3 * u) ^ 3 + 27) -
        3 * (3 * t * (3 * t ^ 2 - 3 * (A * r18 + 3 * u)) - 3 * (y18 * (3 * t ^ 2 - (A * r18 + 3 * u)))) := by
          rw [hP]
    _ = r18 * (2 * A ^ 3 * r18 ^ 2 + 18 * A ^ 2 * u * r18 + 54 * A * u ^ 2 + 27 * A * t - 9 * A * y18) +
        (2 * ((3 * u) ^ 3 + 27) - 3 * (3 * t * (3 * t ^ 2 - 3 * (3 * u)) - 3 * (y18 * (3 * t ^ 2 - 3 * u)))) := by ring
    _ = r18 * (2 * A ^ 3 * r18 ^ 2 + 18 * A ^ 2 * u * r18 + 54 * A * u ^ 2 + 27 * A * t - 9 * A * y18) +
        54 * r18 := by rw [hrem]
    _ = r18 * (2 * A ^ 3 * r18 ^ 2 + 18 * A ^ 2 * u * r18 + 54 * A * u ^ 2 + 27 * A * t - 9 * A * y18 + 54) := by ring

end B28B_2
