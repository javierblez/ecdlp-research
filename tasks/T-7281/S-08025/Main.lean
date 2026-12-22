import Mathlib

namespace ECDLP.R347J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)

theorem f3_omega_diff {R : Type*} [CommRing R] (b ω x1 x2 x3 : R) :
    f3 b (ω * x1) (ω * x2) (ω * x3) - ω * f3 b x1 x2 x3 =
      ω * (ω ^ 3 - 1) *
        (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 -
          2 * x1 * x2 * x3 * (x1 + x2 + x3)) := by
  unfold f3
  ring

theorem H2 (b ω q p x1 x2 x3 : ℤ) (hω : ω ^ 3 - 1 = q * p) :
    ∃ k : ℤ, f3 b (ω * x1) (ω * x2) (ω * x3) - ω * f3 b x1 x2 x3 = k * p := by
  refine ⟨ω * q * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 -
    2 * x1 * x2 * x3 * (x1 + x2 + x3)), ?_⟩
  calc
    f3 b (ω * x1) (ω * x2) (ω * x3) - ω * f3 b x1 x2 x3
        = ω * (ω ^ 3 - 1) *
            (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 -
              2 * x1 * x2 * x3 * (x1 + x2 + x3)) := f3_omega_diff b ω x1 x2 x3
    _ = ω * (q * p) *
            (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 -
              2 * x1 * x2 * x3 * (x1 + x2 + x3)) := by rw [hω]
    _ = ω * q * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 -
          2 * x1 * x2 * x3 * (x1 + x2 + x3)) * p := by ring

theorem f3_omega_equivariant {R : Type*} [CommRing R] (b ω x1 x2 x3 : R) (hω : ω ^ 3 = 1) :
    f3 b (ω * x1) (ω * x2) (ω * x3) = ω * f3 b x1 x2 x3 := by
  apply sub_eq_zero.mp
  rw [f3_omega_diff, sub_eq_zero.mpr hω]
  ring

theorem f3_zero_locus_preserved {R : Type*} [CommRing R] (b ω x1 x2 x3 : R)
    (hω : ω ^ 3 = 1) (hz : f3 b x1 x2 x3 = 0) :
    f3 b (ω * x1) (ω * x2) (ω * x3) = 0 := by
  rw [f3_omega_equivariant b ω x1 x2 x3 hω, hz, mul_zero]

end ECDLP.R347J0
