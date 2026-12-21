import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B21C_1

/-- Coron (CHES 1999) Jacobian coordinate randomization `(X, Y, Z) ↦ (λ^2 X, λ^3 Y, λ Z)`. -/
def coronRand {R : Type*} [CommRing R] (lam : R) (P : R × R × R) : R × R × R :=
  (lam ^ 2 * P.1, lam ^ 3 * P.2.1, lam * P.2.2)

def jacRes {R : Type*} [CommRing R] (a b : R) (P : R × R × R) : R :=
  P.2.1 ^ 2 - (P.1 ^ 3 + a * P.1 * P.2.2 ^ 4 + b * P.2.2 ^ 6)

/-- General `(a, b)` Jacobian doubling (`dbl-2007-bl`). -/
def jacDbl {R : Type*} [CommRing R] (a : R) (P : R × R × R) : R × R × R :=
  let X := P.1; let Y := P.2.1; let Z := P.2.2
  let M := 3 * X ^ 2 + a * Z ^ 4
  let S := 4 * X * Y ^ 2
  let X3 := M ^ 2 - 2 * S
  let Y3 := M * (S - X3) - 8 * Y ^ 4
  let Z3 := 2 * Y * Z
  (X3, Y3, Z3)

/-- General `(a, b)` Jacobian full addition (`add-2007-bl`). -/
def jacAdd {R : Type*} [CommRing R] (P Q : R × R × R) : R × R × R :=
  let X1 := P.1; let Y1 := P.2.1; let Z1 := P.2.2
  let X2 := Q.1; let Y2 := Q.2.1; let Z2 := Q.2.2
  let U1 := X1 * Z2 ^ 2; let U2 := X2 * Z1 ^ 2
  let S1 := Y1 * Z2 ^ 3; let S2 := Y2 * Z1 ^ 3
  let H := U2 - U1; let r := S2 - S1
  let H2 := H ^ 2; let H3 := H * H2; let V := U1 * H2
  let X3 := r ^ 2 - H3 - 2 * V
  let Y3 := r * (V - X3) - S1 * H3
  let Z3 := H * Z1 * Z2
  (X3, Y3, Z3)

/-- Coron (CHES 1999) Randomized Projective Coordinates DPA Countermeasure Theorem over ANY `CommRing R`:
    1. Curve residual scales by `λ^6`: `jacRes a b (coronRand λ P) = λ^6 * jacRes a b P`.
    2. Group action composition: `coronRand μ (coronRand λ P) = coronRand (μ * λ) P`.
    3. Doubling mask propagation: `jacDbl a (coronRand λ P) = coronRand (λ^4) (jacDbl a P)`.
    4. Full-addition independent-mask propagation:
       `jacAdd (coronRand λ P) (coronRand μ Q) = coronRand ((λ * μ)^3) (jacAdd P Q)`. -/
theorem coron_randomized_jacobian_ring_laws {R : Type*} [CommRing R]
    (a b lam mu : R) (P Q : R × R × R) :
    (jacRes a b (coronRand lam P) = lam ^ 6 * jacRes a b P) ∧
    (coronRand mu (coronRand lam P) = coronRand (mu * lam) P) ∧
    (jacDbl a (coronRand lam P) = coronRand (lam ^ 4) (jacDbl a P)) ∧
    (jacAdd (coronRand lam P) (coronRand mu Q) = coronRand ((lam * mu) ^ 3) (jacAdd P Q)) := by
  refine ⟨by unfold jacRes coronRand; ring, ?_, ?_, ?_⟩
  · unfold coronRand; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold jacDbl coronRand; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold jacAdd coronRand; apply Prod.ext; · ring
    apply Prod.ext <;> ring

/-- Exact affine-point invariance of Coron Jacobian randomization over ANY `Field F`:
    for any `λ ≠ 0` and `Z ≠ 0`, `coronRand λ (X, Y, Z)` represents the EXACT same affine point
    `(X / Z^2, Y / Z^3)`! -/
theorem coron_rand_affine_invariant {F : Type*} [Field F] (lam X Y Z : F)
    (hlam : lam ≠ 0) (hZ : Z ≠ 0) :
    let R := coronRand lam (X, Y, Z)
    (R.1 / R.2.2 ^ 2 = X / Z ^ 2) ∧ (R.2.1 / R.2.2 ^ 3 = Y / Z ^ 3) := by
  unfold coronRand; dsimp only
  constructor <;> field_simp

end B21C_1
