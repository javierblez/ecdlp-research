import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31G_1

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) Modified Jacobian doubling (`3M + 5S`, `b`-independent!). -/
def cmoDbl {R : Type*} [CommRing R] (P : R × R × R × R) : R × R × R × R :=
  let (X, Y, Z, W) := P
  let S := 4 * X * Y ^ 2
  let U := 8 * Y ^ 4
  let M := 3 * X ^ 2 + W
  let X' := M ^ 2 - 2 * S
  let Y' := M * (S - X') - U
  let Z' := 2 * Y * Z
  let W' := 2 * U * W
  (X', Y', Z', W')

def affDbl {F : Type*} [Field F] (a : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 + a) / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

/-- Cohen-Miyaji-Ono (1998) Modified Jacobian `(X, Y, Z, W = a*Z^4)` Doubling (`3M + 5S`) Invariant,
    Curve Preservation, Affine Equivalence & Homogeneity Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem cmo1998_modified_jacobian_dbl {F : Type*} [Field F]
    (a b l X Y Z : F) (h2 : (2 : F) ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hon : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    let (X', Y', Z', W') := cmoDbl (X, Y, Z, a * Z ^ 4)
    (W' = a * Z' ^ 4) ∧
    (Y' ^ 2 = X' ^ 3 + a * X' * Z' ^ 4 + b * Z' ^ 6) ∧
    ((X' / Z' ^ 2, Y' / Z' ^ 3) = affDbl a (X / Z ^ 2, Y / Z ^ 3)) ∧
    (cmoDbl (l ^ 2 * X, l ^ 3 * Y, l * Z, l ^ 4 * (a * Z ^ 4)) =
      (l ^ 8 * X', l ^ 12 * Y', l ^ 4 * Z', l ^ 16 * W')) := by
  dsimp only
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2 h4
  refine ⟨by unfold cmoDbl; dsimp only; ring, ?_, ?_, ?_⟩
  · unfold cmoDbl; dsimp only
    rw [← sub_eq_zero]
    have h0 : Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) = 0 := by rw [hon]; ring
    calc ((3 * X ^ 2 + a * Z ^ 4) * (4 * X * Y ^ 2 - ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2))) -
            8 * Y ^ 4) ^ 2 -
          (((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
            a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
            b * (2 * Y * Z) ^ 6)
        = 64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)) := by ring
      _ = 64 * Y ^ 6 * 0 := by rw [h0]
      _ = 0 := by ring
  · unfold cmoDbl affDbl; dsimp only
    apply Prod.ext
    · field_simp [h2, h4, hY, hZ]; ring
    · field_simp [h2, h4, h8, hY, hZ]; ring
  · unfold cmoDbl; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end B31G_1
