import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B31C_2

def p448 : ℤ := 2 ^ 224 * 2 ^ 224 - 2 ^ 224 - 1
def v448 : ℤ := 355293926785568175264127502063783334808976399387714271831880898435169088786967410002932673765864550910142774147268105838985595290606362

/-- Concrete RFC 7748 `Curve448` Base Point (`u = 5`) Certificate & Universal RFC 7748 Section 4.1
    `4`-Isogeny Pair `E_d ↔ M_{2 - 4*d}` over ANY `Field F`. -/
theorem curve448_and_universal_rfc7748_4isogeny {F : Type*} [Field F]
    (d x y u v : F)
    (hed : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) (hx : x ≠ 0)
    (hmont : v ^ 2 = u ^ 3 + (2 - 4 * d) * u ^ 2 + u)
    (hden1 : u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1 ≠ 0)
    (hden2 : u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u ≠ 0) :
    (0 < v448 ∧ v448 < p448 ∧
      v448 ^ 2 % p448 = (5 ^ 3 + 156326 * 5 ^ 2 + 5) % p448 ∧
      (156326 : ℤ) = 2 - 4 * (-39081)) ∧
    (let u' := y ^ 2 / x ^ 2
     let v' := (2 - x ^ 2 - y ^ 2) * y / x ^ 3
     v' ^ 2 = u' ^ 3 + (2 - 4 * d) * u' ^ 2 + u') ∧
    (let x' := 4 * v * (u ^ 2 - 1) / (u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1)
     let y' := -(u ^ 5 - 2 * u ^ 3 - 4 * u * v ^ 2 + u) /
         (u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u)
     x' ^ 2 + y' ^ 2 = 1 + d * x' ^ 2 * y' ^ 2) := by
  dsimp only
  refine ⟨by unfold p448 v448; norm_num, ?_, ?_⟩
  · field_simp [hx]
    rw [← sub_eq_zero]
    calc y ^ 2 * (2 - x ^ 2 - y ^ 2) ^ 2 - y ^ 2 * (y ^ 2 * (y ^ 2 + x ^ 2 * (2 - 4 * d)) + x ^ 4)
        = 4 * y ^ 2 * (1 + d * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2)) := by ring
      _ = 4 * y ^ 2 * (1 + d * x ^ 2 * y ^ 2 - (1 + d * x ^ 2 * y ^ 2)) := by rw [hed]
      _ = 0 := by ring
  · set D1 := u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1
    set D2 := u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u
    have hD1 : D1 ≠ 0 := hden1
    have hD2 : D2 ≠ 0 := hden2
    field_simp [hD1, hD2]
    dsimp only [D1, D2]
    have hv4 : v ^ 4 = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 2 := by
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 2 := by rw [hmont]
    have hv6 : v ^ 6 = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 3 := by
      calc v ^ 6 = (v ^ 2) ^ 3 := by ring
        _ = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 3 := by rw [hmont]
    have hv8 : v ^ 8 = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 4 := by
      calc v ^ 8 = (v ^ 2) ^ 4 := by ring
        _ = (u ^ 3 + (2 - 4 * d) * u ^ 2 + u) ^ 4 := by rw [hmont]
    ring_nf
    simp only [hmont, hv4, hv6, hv8]
    ring

end B31C_2
