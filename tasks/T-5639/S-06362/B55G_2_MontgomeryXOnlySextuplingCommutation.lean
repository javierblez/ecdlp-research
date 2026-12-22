import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B55G_2

def xDBL {R : Type*} [CommRing R] (A X Z : R) : R × R :=
  ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2))

def xTPL {R : Type*} [CommRing R] (A X Z : R) : R × R :=
  (X * (X ^ 4 - 6 * X ^ 2 * Z ^ 2 - 4 * A * X * Z ^ 3 - 3 * Z ^ 4) ^ 2,
   Z * (3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4) ^ 2)

/-- Montgomery `x`-Only Projective Sextupling Commutation `xDBL(xTPL(P)) = xTPL(xDBL(P))` (`[6]P`):
    Exact `CommRing` Projective Equality `X23*Z32 = X32*Z23`, `(X ↔ Z)` Invariance & Degree-36 Homogeneity. -/
theorem montgomery_xonly_sextupling_commutation {R : Type*} [CommRing R]
    (A X Z c : R) :
    let (X3, Z3) := xTPL A X Z
    let (X23, Z23) := xDBL A X3 Z3
    let (X2, Z2) := xDBL A X Z
    let (X32, Z32) := xTPL A X2 Z2
    (X23 = X32 ∧ Z23 = Z32) ∧
    (X23 * Z32 = X32 * Z23) ∧
    (xDBL A (xTPL A Z X).1 (xTPL A Z X).2 = (X23, Z23)) ∧
    (xTPL A (xDBL A Z X).1 (xDBL A Z X).2 = (X32, Z32)) ∧
    (xDBL A (xTPL A (c * X) (c * Z)).1 (xTPL A (c * X) (c * Z)).2 = (c ^ 36 * X23, c ^ 36 * Z23)) ∧
    (xTPL A (xDBL A (c * X) (c * Z)).1 (xDBL A (c * X) (c * Z)).2 = (c ^ 36 * X32, c ^ 36 * Z32)) := by
  have hdbl_sym : ∀ u v : R, xDBL A v u = xDBL A u v := fun u v => by
    unfold xDBL; apply Prod.ext <;> ring
  have htpl_sym : ∀ u v : R, xTPL A v u = ((xTPL A u v).2, (xTPL A u v).1) := fun u v => by
    unfold xTPL; apply Prod.ext <;> ring
  have hdbl_hom : ∀ s u v : R, xDBL A (s * u) (s * v) = (s ^ 4 * (xDBL A u v).1, s ^ 4 * (xDBL A u v).2) :=
    fun s u v => by unfold xDBL; apply Prod.ext <;> ring
  have htpl_hom : ∀ s u v : R, xTPL A (s * u) (s * v) = (s ^ 9 * (xTPL A u v).1, s ^ 9 * (xTPL A u v).2) :=
    fun s u v => by unfold xTPL; apply Prod.ext <;> ring
  dsimp only
  have hcomm : (xDBL A (xTPL A X Z).1 (xTPL A X Z).2).1 = (xTPL A (xDBL A X Z).1 (xDBL A X Z).2).1 ∧
      (xDBL A (xTPL A X Z).1 (xTPL A X Z).2).2 = (xTPL A (xDBL A X Z).1 (xDBL A X Z).2).2 := by
    set P := X ^ 4 - 6 * X ^ 2 * Z ^ 2 - 4 * A * X * Z ^ 3 - 3 * Z ^ 4
    set Q := 3 * X ^ 4 + 4 * A * X ^ 3 * Z + 6 * X ^ 2 * Z ^ 2 - Z ^ 4
    set U := (X ^ 2 - Z ^ 2) ^ 2
    set V := 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)
    set R8 := (X ^ 8 + 28 * X ^ 6 * Z ^ 2 + 6 * X ^ 4 * Z ^ 4 + 28 * X ^ 2 * Z ^ 6 + Z ^ 8) +
              4 * A * X * Z * (X ^ 6 + 7 * X ^ 4 * Z ^ 2 + 7 * X ^ 2 * Z ^ 4 + Z ^ 6) +
              16 * A ^ 2 * X ^ 4 * Z ^ 4
    have hfac1 : X ^ 2 * P ^ 4 - Z ^ 2 * Q ^ 4 =
        (X ^ 2 - Z ^ 2) * (U ^ 4 - 6 * U ^ 2 * V ^ 2 - 4 * A * U * V ^ 3 - 3 * V ^ 4) := by
      dsimp only [P, Q, U, V]; ring
    have hfacR : 3 * U ^ 4 + 4 * A * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 - V ^ 4 = P * Q * R8 := by
      dsimp only [P, Q, U, V, R8]; ring
    have hfacZ : X ^ 2 * P ^ 4 + A * X * Z * P ^ 2 * Q ^ 2 + Z ^ 2 * Q ^ 4 =
        (X ^ 2 + A * X * Z + Z ^ 2) * R8 ^ 2 := by
      dsimp only [P, Q, R8]; ring
    unfold xDBL xTPL; dsimp only
    constructor
    · change ((X * P ^ 2) ^ 2 - (Z * Q ^ 2) ^ 2) ^ 2 =
        U * (U ^ 4 - 6 * U ^ 2 * V ^ 2 - 4 * A * U * V ^ 3 - 3 * V ^ 4) ^ 2
      calc ((X * P ^ 2) ^ 2 - (Z * Q ^ 2) ^ 2) ^ 2
          = (X ^ 2 * P ^ 4 - Z ^ 2 * Q ^ 4) ^ 2 := by ring
        _ = ((X ^ 2 - Z ^ 2) * (U ^ 4 - 6 * U ^ 2 * V ^ 2 - 4 * A * U * V ^ 3 - 3 * V ^ 4)) ^ 2 := by rw [hfac1]
        _ = U * (U ^ 4 - 6 * U ^ 2 * V ^ 2 - 4 * A * U * V ^ 3 - 3 * V ^ 4) ^ 2 := by dsimp only [U]; ring
    · change 4 * (X * P ^ 2) * (Z * Q ^ 2) *
          ((X * P ^ 2) ^ 2 + A * (X * P ^ 2) * (Z * Q ^ 2) + (Z * Q ^ 2) ^ 2) =
        V * (3 * U ^ 4 + 4 * A * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 - V ^ 4) ^ 2
      rw [hfacR]
      calc 4 * (X * P ^ 2) * (Z * Q ^ 2) *
            ((X * P ^ 2) ^ 2 + A * (X * P ^ 2) * (Z * Q ^ 2) + (Z * Q ^ 2) ^ 2)
          = 4 * X * Z * P ^ 2 * Q ^ 2 * (X ^ 2 * P ^ 4 + A * X * Z * P ^ 2 * Q ^ 2 + Z ^ 2 * Q ^ 4) := by ring
        _ = 4 * X * Z * P ^ 2 * Q ^ 2 * ((X ^ 2 + A * X * Z + Z ^ 2) * R8 ^ 2) := by rw [hfacZ]
        _ = V * (P * Q * R8) ^ 2 := by dsimp only [V]; ring
  refine ⟨hcomm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomm.1, hcomm.2]
  · rw [htpl_sym X Z]; dsimp only; exact hdbl_sym _ _
  · rw [hdbl_sym X Z]
  · rw [htpl_hom c X Z]; dsimp only; rw [hdbl_hom (c ^ 9)]; apply Prod.ext <;> ring
  · rw [hdbl_hom c X Z]; dsimp only; rw [htpl_hom (c ^ 4)]; apply Prod.ext <;> ring

end B55G_2
