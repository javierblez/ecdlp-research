import Mathlib.Tactic.Ring

namespace B17H_1

/-- Direct `j = 0` (`a = 0`) Jacobian tripling `[3](X, Y, Z)` (Bernstein-Lange `tpl-2007-bl`). -/
def j0JacTriple {R : Type*} [CommRing R] (X Y Z : R) : R × R × R :=
  let M := 3 * X ^ 2
  let E := 12 * X * Y ^ 2 - 9 * X ^ 4
  let T := 16 * Y ^ 4
  let U := 2 * M * E - T
  (4 * (X * E ^ 2 - 4 * Y ^ 2 * U),
   8 * Y * (U * (T - U) - E ^ 3),
   2 * Z * E)

/-- Exact `j = 0` Jacobian tripling curve preservation, 3-torsion denominator factorization, and
    CM `φ`-equivariance over ANY `CommRing R`:
    1. `Y3^2 = X3^3 + b*Z3^6` via the curve-independent identity `Y3^2 - X3^3 = 64*E^6*(Y^2 - X^3)`.
    2. `Z3 = 6 * X * Z * (X^3 + 4*b*Z^6)` (vanishing iff `X = 0`, `Z = 0`, or `X^3 + 4*b*Z^6 = 0` — the exact `j = 0` 3-torsion locus!).
    3. For any `β` with `β^3 = 1`, `j0JacTriple (β * X) Y Z = (X3, Y3, β * Z3)`, which represents
       the exact Jacobian point `φ([3]P) = (β*X3, Y3, Z3)` since `β^2 * (β*X3) = X3` and `β^3 = 1`! -/
theorem j0_jacobian_tripling_laws {R : Type*} [CommRing R] (b β X Y Z : R)
    (hpt : Y ^ 2 = X ^ 3 + b * Z ^ 6) (hβ : β ^ 3 = 1) :
    let P3 := j0JacTriple X Y Z
    (P3.2.1 ^ 2 = P3.1 ^ 3 + b * P3.2.2 ^ 6) ∧
    (P3.2.2 = 6 * X * Z * (X ^ 3 + 4 * b * Z ^ 6)) ∧
    (j0JacTriple (β * X) Y Z = (P3.1, P3.2.1, β * P3.2.2)) ∧
    (P3.1 * Z ^ 2 = (β * P3.1) * (β * Z) ^ 2) := by
  dsimp only
  have hid : (j0JacTriple X Y Z).2.1 ^ 2 - (j0JacTriple X Y Z).1 ^ 3 =
      64 * (12 * X * Y ^ 2 - 9 * X ^ 4) ^ 6 * (Y ^ 2 - X ^ 3) := by
    unfold j0JacTriple; ring
  have hYsub : Y ^ 2 - X ^ 3 = b * Z ^ 6 := by rw [hpt]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hZ6 : (j0JacTriple X Y Z).2.2 ^ 6 = 64 * (12 * X * Y ^ 2 - 9 * X ^ 4) ^ 6 * Z ^ 6 := by
      unfold j0JacTriple; ring
    have hdiff : (j0JacTriple X Y Z).2.1 ^ 2 - (j0JacTriple X Y Z).1 ^ 3 =
        b * (j0JacTriple X Y Z).2.2 ^ 6 := by
      rw [hid, hYsub, hZ6]; ring
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hdiff)
  · unfold j0JacTriple; dsimp only
    calc 2 * Z * (12 * X * Y ^ 2 - 9 * X ^ 4)
        = 2 * Z * (12 * X * (X ^ 3 + b * Z ^ 6) - 9 * X ^ 4) := by rw [hpt]
      _ = 6 * X * Z * (X ^ 3 + 4 * b * Z ^ 6) := by ring
  · unfold j0JacTriple
    have hβ4 : β ^ 4 = β := by calc β ^ 4 = β ^ 3 * β := by ring
      _ = 1 * β := by rw [hβ]
      _ = β := by ring
    have hβ6 : β ^ 6 = 1 := by calc β ^ 6 = (β ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hβ]
      _ = 1 := by ring
    have hβ9 : β ^ 9 = 1 := by calc β ^ 9 = (β ^ 3) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hβ]
      _ = 1 := by ring
    have hβ12 : β ^ 12 = 1 := by calc β ^ 12 = (β ^ 3) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [hβ]
      _ = 1 := by ring
    apply Prod.ext
    · calc 4 * (β * X * (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4) ^ 2 -
            4 * Y ^ 2 * (2 * (3 * (β * X) ^ 2) * (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4) - 16 * Y ^ 4))
          = 4 * (β ^ 3 * X * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4) ^ 2 -
            4 * Y ^ 2 * (2 * (3 * β ^ 3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4) - 16 * Y ^ 4)) := by ring
        _ = 4 * (X * (12 * X * Y ^ 2 - 9 * X ^ 4) ^ 2 -
            4 * Y ^ 2 * (2 * (3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * X ^ 4) - 16 * Y ^ 4)) := by rw [hβ]; ring
    · apply Prod.ext
      · calc 8 * Y * ((2 * (3 * (β * X) ^ 2) * (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4) - 16 * Y ^ 4) *
              (16 * Y ^ 4 - (2 * (3 * (β * X) ^ 2) * (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4) - 16 * Y ^ 4)) -
              (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4) ^ 3)
            = 8 * Y * ((2 * (3 * β ^ 3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4) - 16 * Y ^ 4) *
              (16 * Y ^ 4 - (2 * (3 * β ^ 3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4) - 16 * Y ^ 4)) -
              β ^ 3 * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4) ^ 3) := by ring
          _ = 8 * Y * ((2 * (3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * X ^ 4) - 16 * Y ^ 4) *
              (16 * Y ^ 4 - (2 * (3 * X ^ 2) * (12 * X * Y ^ 2 - 9 * X ^ 4) - 16 * Y ^ 4)) -
              (12 * X * Y ^ 2 - 9 * X ^ 4) ^ 3) := by rw [hβ]; ring
      · calc 2 * Z * (12 * (β * X) * Y ^ 2 - 9 * (β * X) ^ 4)
            = β * (2 * Z * (12 * X * Y ^ 2 - 9 * β ^ 3 * X ^ 4)) := by ring
          _ = β * (2 * Z * (12 * X * Y ^ 2 - 9 * X ^ 4)) := by rw [hβ]; ring
  · calc (j0JacTriple X Y Z).1 * Z ^ 2
        = (j0JacTriple X Y Z).1 * Z ^ 2 * 1 := by ring
      _ = (j0JacTriple X Y Z).1 * Z ^ 2 * β ^ 3 := by rw [hβ]
      _ = (β * (j0JacTriple X Y Z).1) * (β * Z) ^ 2 := by ring

end B17H_1
