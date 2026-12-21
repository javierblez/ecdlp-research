import Mathlib.Tactic.Ring

namespace B10F_2

/-- Sylvester resultant of two quadratic polynomials `A1*s^2 + B1*s + C1` and `A2*s^2 + B2*s + C2`. -/
def quadResultant {R : Type*} [CommRing R] (A1 B1 C1 A2 B2 C2 : R) : R :=
  (A1 * C2 - A2 * C1) ^ 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1)

/-- Exact Sylvester resultant vanishing over ANY `CommRing R`: if two quadratics share a common
    root `s`, then `quadResultant A1 B1 C1 A2 B2 C2 = 0` with zero division or case splits. -/
theorem quadResultant_eq_zero_of_common_root {R : Type*} [CommRing R]
    (A1 B1 C1 A2 B2 C2 s : R)
    (h1 : A1 * s ^ 2 + B1 * s + C1 = 0)
    (h2 : A2 * s ^ 2 + B2 * s + C2 = 0) :
    quadResultant A1 B1 C1 A2 B2 C2 = 0 := by
  unfold quadResultant
  have hlin : (A1 * B2 - A2 * B1) * s = -(A1 * C2 - A2 * C1) := by
    calc (A1 * B2 - A2 * B1) * s
        = A1 * (A2 * s ^ 2 + B2 * s + C2) - A2 * (A1 * s ^ 2 + B1 * s + C1) -
            (A1 * C2 - A2 * C1) := by ring
      _ = A1 * 0 - A2 * 0 - (A1 * C2 - A2 * C1) := by rw [h2, h1]
      _ = -(A1 * C2 - A2 * C1) := by ring
  have hsq : (A1 * B2 - A2 * B1) * s ^ 2 = B1 * C2 - B2 * C1 := by
    calc (A1 * B2 - A2 * B1) * s ^ 2
        = B2 * (A1 * s ^ 2 + B1 * s + C1) - B1 * (A2 * s ^ 2 + B2 * s + C2) +
            (B1 * C2 - B2 * C1) := by ring
      _ = B2 * 0 - B1 * 0 + (B1 * C2 - B2 * C1) := by rw [h1, h2]
      _ = B1 * C2 - B2 * C1 := by ring
  calc (A1 * C2 - A2 * C1) ^ 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1)
      = (-(A1 * C2 - A2 * C1)) ^ 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1) := by ring
    _ = ((A1 * B2 - A2 * B1) * s) ^ 2 -
          (A1 * B2 - A2 * B1) * ((A1 * B2 - A2 * B1) * s ^ 2) := by rw [← hlin, ← hsq]
    _ = 0 := by ring

/-- `j = 0` Semaev 4-point elimination `f_4(b; x1, x2, x3, x4) = Res_s(f_3(x1,x2,s), f_3(x3,x4,s))`
    vanishes whenever `s = x(P1 + P2)` satisfies both `f_3` quadratics, and at 3-torsion `x1 = 0`,
    `f_3(b; 0, x2, x3) = x2^2 * x3^2 - 4*b*(x2 + x3)`. -/
theorem j0_semaev_f4_elim_and_3torsion {R : Type*} [CommRing R] (b x1 x2 x3 x4 s : R)
    (h12 : (x1 - x2) ^ 2 * s ^ 2 + (-2 * (x1 * x2 * (x1 + x2) + 2 * b)) * s +
           (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) = 0)
    (h34 : (x3 - x4) ^ 2 * s ^ 2 + (-2 * (x3 * x4 * (x3 + x4) + 2 * b)) * s +
           (x3 ^ 2 * x4 ^ 2 - 4 * b * (x3 + x4)) = 0) :
    quadResultant
      ((x1 - x2) ^ 2) (-2 * (x1 * x2 * (x1 + x2) + 2 * b)) (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))
      ((x3 - x4) ^ 2) (-2 * (x3 * x4 * (x3 + x4) + 2 * b)) (x3 ^ 2 * x4 ^ 2 - 4 * b * (x3 + x4)) = 0 ∧
    ((0 - x2) ^ 2 * x3 ^ 2 - 2 * (0 * x2 * (0 + x2) + 2 * b) * x3 +
      0 ^ 2 * x2 ^ 2 - 4 * b * (0 + x2) = x2 ^ 2 * x3 ^ 2 - 4 * b * (x2 + x3)) := by
  exact ⟨quadResultant_eq_zero_of_common_root _ _ _ _ _ _ s h12 h34, by ring⟩

end B10F_2
