import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29E_1

/-- Standalone RFC 7748 Montgomery `xDBL` (`4*a24 = A + 2`). -/
def montXDBL {R : Type*} [CommRing R] (a24 : R) (P : R × R) : R × R :=
  let (X, Z) := P
  let t1 := (X + Z) ^ 2
  let t2 := (X - Z) ^ 2
  let E := t1 - t2
  (t1 * t2, E * (t2 + a24 * E))

/-- Standalone RFC 7748 Montgomery differential `xADD` with `Z1 = 1` (`x1`). -/
def montXADD {R : Type*} [CommRing R] (x1 : R) (P Q : R × R) : R × R :=
  let (X2, Z2) := P
  let (X3, Z3) := Q
  let DA := (X3 - Z3) * (X2 + Z2)
  let CB := (X3 + Z3) * (X2 - Z2)
  ((DA + CB) ^ 2, x1 * (DA - CB) ^ 2)

/-- RFC 7748 Combined Montgomery Ladder Step `xDBLADD` (`6M + 4S + 1C`, sharing `A = X2 + Z2`, `B = X2 - Z2`). -/
def montXDBLADD {R : Type*} [CommRing R] (a24 x1 : R) (P Q : R × R) : (R × R) × (R × R) :=
  let (X2, Z2) := P
  let (X3, Z3) := Q
  let A := X2 + Z2
  let AA := A ^ 2
  let B := X2 - Z2
  let BB := B ^ 2
  let E := AA - BB
  let C := X3 + Z3
  let D := X3 - Z3
  let DA := D * A
  let CB := C * B
  let X5 := (DA + CB) ^ 2
  let Z5 := x1 * (DA - CB) ^ 2
  let X4 := AA * BB
  let Z4 := E * (BB + a24 * E)
  ((X4, Z4), (X5, Z5))

/-- RFC 7748 Montgomery Ladder Combined `xDBLADD` Equivalence, Projective Homogeneity, and Expanded
    Weierstrass-Parameter Identity (`4*a24 = A + 2`) Theorem over ANY `CommRing R`. -/
theorem montgomery_xdbladd_exact_and_homog {R : Type*} [CommRing R]
    (A a24 x1 l2 l3 X2 Z2 X3 Z3 : R) (ha24 : 4 * a24 = A + 2) :
    let ((X4, Z4), (X5, Z5)) := montXDBLADD a24 x1 (X2, Z2) (X3, Z3)
    ((X4, Z4) = montXDBL a24 (X2, Z2)) ∧
    ((X5, Z5) = montXADD x1 (X2, Z2) (X3, Z3)) ∧
    (montXDBLADD a24 x1 (l2 * X2, l2 * Z2) (l3 * X3, l3 * Z3) =
      ((l2 ^ 4 * X4, l2 ^ 4 * Z4), ((l2 * l3) ^ 2 * X5, (l2 * l3) ^ 2 * Z5))) ∧
    (X4 = (X2 ^ 2 - Z2 ^ 2) ^ 2 ∧ Z4 = 4 * X2 * Z2 * (X2 ^ 2 + A * X2 * Z2 + Z2 ^ 2)) ∧
    (X5 = 4 * (X2 * X3 - Z2 * Z3) ^ 2 ∧ Z5 = 4 * x1 * (X2 * Z3 - Z2 * X3) ^ 2) := by
  dsimp only [montXDBLADD, montXDBL, montXADD]
  refine ⟨rfl, rfl, ?_, ⟨by ring, ?_⟩, ⟨by ring, by ring⟩⟩
  · refine Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring))
  · calc ((X2 + Z2) ^ 2 - (X2 - Z2) ^ 2) * ((X2 - Z2) ^ 2 + a24 * ((X2 + Z2) ^ 2 - (X2 - Z2) ^ 2))
        = 4 * X2 * Z2 * (X2 ^ 2 + (4 * a24 - 2) * X2 * Z2 + Z2 ^ 2) := by ring
      _ = 4 * X2 * Z2 * (X2 ^ 2 + ((A + 2) - 2) * X2 * Z2 + Z2 ^ 2) := by rw [ha24]
      _ = 4 * X2 * Z2 * (X2 ^ 2 + A * X2 * Z2 + Z2 ^ 2) := by ring

end B29E_1
