import Mathlib.Tactic

/-!
# T-9506: Projective Hessian Curve Addition Soundness and Order-3 Cyclic Automorphism

Standalone Lean 4 + Mathlib formalization over an arbitrary commutative ring `[CommRing R]`
(`import Mathlib.Tactic` only, zero `sorry`, zero custom axioms):
1. Projective Hessian curve predicate `OnHessian d X Y Z : Prop := X^3 + Y^3 + Z^3 = 3*d*X*Y*Z`
   and Joye–Quisquater / Sylvester projective addition `hessAdd`.
2. Universal `[CommRing R]` cofactor identity `H3 = A1 * H1 + A2 * H2` proving exact addition
   soundness `hessAdd_sound`.
3. Order-3 cyclic coordinate permutation `sigma (X, Y, Z) = (Y, Z, X)`: curve preservation
   `sigma_preserves_OnHessian` (and `iff`) and exact period 3 `sigma_order_three`.
4. Projective anti-symmetry `hessAdd_antisymm` (`hessAdd Q P = (-X3, -Y3, -Z3)`) and cyclic
   equivariance `hessAdd_sigma_equiv` (`hessAdd (sigma P) (sigma Q) = sigma (sigma (hessAdd P Q))`,
   reflecting the group law `sigma(P) = P + T3` with `T3 = (-1 : 0 : 1)` of order 3, so
   `(P + T3) + (Q + T3) = (P + Q) + 2*T3 = (P + Q) - T3 = sigma^2(P + Q)`).
5. Projective homogeneity, neutral element `(1 : -1 : 0)`, negation `(X, Y, Z) ↦ (Y, X, Z)`,
   inverse law `P + (-P) = O`, explicit `3`-torsion translation `hessAdd P (-1, 0, 1) = (-Y) • sigma P`,
   and Joye–Quisquater unified doubling `hessAdd (sigma (sigma P)) (sigma P)` soundness.
-/

namespace ECDLP.Hessian

/-- Projective Hessian curve predicate `H_d : X^3 + Y^3 + Z^3 = 3*d*X*Y*Z` over any `[CommRing R]`. -/
def OnHessian {R : Type*} [CommRing R] (d X Y Z : R) : Prop :=
  X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * d * X * Y * Z

/-- Joye–Quisquater / Sylvester projective addition law on `H_d`. -/
def hessAdd {R : Type*} [CommRing R] (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  (Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1,
   X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1,
   Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1)

/-- Order-3 cyclic coordinate permutation `sigma(X, Y, Z) = (Y, Z, X)`. -/
def sigma {R : Type*} (P : R × R × R) : R × R × R :=
  (P.2.1, P.2.2, P.1)

/-- Hessian projective negation `hessNeg(X, Y, Z) = (Y, X, Z)` (relative to neutral `(1, -1, 0)`). -/
def hessNeg {R : Type*} (P : R × R × R) : R × R × R :=
  (P.2.1, P.1, P.2.2)

/-- Projective scalar scaling `s • (X, Y, Z) = (s*X, s*Y, s*Z)`. -/
def projScale {R : Type*} [CommRing R] (s : R) (P : R × R × R) : R × R × R :=
  (s * P.1, s * P.2.1, s * P.2.2)

/-- Joye–Quisquater unified projective doubling `hessDbl P = hessAdd (sigma (sigma P)) (sigma P)`. -/
def hessDbl {R : Type*} [CommRing R] (P : R × R × R) : R × R × R :=
  hessAdd (sigma (sigma P)) (sigma P)

/-- Universal `[CommRing R]` polynomial cofactor identity for Hessian projective addition:
`H(X3, Y3, Z3) = A1 * H(X1, Y1, Z1) + A2 * H(X2, Y2, Z2)` identically in `R[d, X1, Y1, Z1, X2, Y2, Z2]`. -/
theorem hessAdd_polynomial_identity {R : Type*} [CommRing R]
    (d X1 Y1 Z1 X2 Y2 Z2 : R) :
    let X3 := Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1
    let Y3 := X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1
    let Z3 := Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1
    let H1 := X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - 3 * d * X1 * Y1 * Z1
    let H2 := X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 - 3 * d * X2 * Y2 * Z2
    let A1 := (X1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3)
              - 3 * (X1 * Y1 * Z1) * (X2 * Y2 * Z2) ^ 2
    let A2 := -(X2 ^ 3 * Y1 ^ 3 * Z1 ^ 3 + Y2 ^ 3 * X1 ^ 3 * Z1 ^ 3 + Z2 ^ 3 * X1 ^ 3 * Y1 ^ 3)
              + 3 * (X1 * Y1 * Z1) ^ 2 * (X2 * Y2 * Z2)
    X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 - 3 * d * X3 * Y3 * Z3 = A1 * H1 + A2 * H2 := by
  dsimp only
  ring

/-- Target 1: **Addition soundness** over an arbitrary `[CommRing R]`.
If `OnHessian d X1 Y1 Z1` and `OnHessian d X2 Y2 Z2`, then `OnHessian d X3 Y3 Z3`
for `(X3, Y3, Z3) = hessAdd (X1, Y1, Z1) (X2, Y2, Z2)`. -/
theorem hessAdd_sound {R : Type*} [CommRing R] {d : R} {P Q : R × R × R}
    (hP : OnHessian d P.1 P.2.1 P.2.2) (hQ : OnHessian d Q.1 Q.2.1 Q.2.2) :
    OnHessian d (hessAdd P Q).1 (hessAdd P Q).2.1 (hessAdd P Q).2.2 := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold OnHessian at hP hQ ⊢
  unfold hessAdd
  dsimp only at hP hQ ⊢
  have hid := hessAdd_polynomial_identity d X1 Y1 Z1 X2 Y2 Z2
  dsimp only at hid
  have h1 : X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 - 3 * d * X1 * Y1 * Z1 = 0 := sub_eq_zero.mpr hP
  have h2 : X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 - 3 * d * X2 * Y2 * Z2 = 0 := sub_eq_zero.mpr hQ
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid

/-- Coordinate-level corollary of `hessAdd_sound` stated directly on `(X1, Y1, Z1)` and `(X2, Y2, Z2)`. -/
theorem hessAdd_sound_coords {R : Type*} [CommRing R] {d X1 Y1 Z1 X2 Y2 Z2 : R}
    (h1 : OnHessian d X1 Y1 Z1) (h2 : OnHessian d X2 Y2 Z2) :
    OnHessian d
      (Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1)
      (X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1)
      (Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1) :=
  hessAdd_sound (P := (X1, Y1, Z1)) (Q := (X2, Y2, Z2)) h1 h2

/-- Target 2a: **Order-3 cyclic automorphism preserves `OnHessian`**. -/
theorem sigma_preserves_OnHessian {R : Type*} [CommRing R] {d : R} {P : R × R × R}
    (hP : OnHessian d P.1 P.2.1 P.2.2) :
    OnHessian d (sigma P).1 (sigma P).2.1 (sigma P).2.2 := by
  rcases P with ⟨X, Y, Z⟩
  unfold OnHessian at hP ⊢
  unfold sigma
  dsimp only at hP ⊢
  calc
    Y ^ 3 + Z ^ 3 + X ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
    _ = 3 * d * X * Y * Z := hP
    _ = 3 * d * Y * Z * X := by ring

/-- Equivalence form of cyclic invariance: `OnHessian d (sigma P) ↔ OnHessian d P`. -/
theorem sigma_OnHessian_iff {R : Type*} [CommRing R] (d : R) (P : R × R × R) :
    OnHessian d (sigma P).1 (sigma P).2.1 (sigma P).2.2 ↔ OnHessian d P.1 P.2.1 P.2.2 := by
  constructor
  · intro h
    have h2 := sigma_preserves_OnHessian h
    have h3 := sigma_preserves_OnHessian h2
    simpa [sigma] using h3
  · exact sigma_preserves_OnHessian

/-- Target 2b: **Exact period 3**: `sigma (sigma (sigma P)) = P`. -/
theorem sigma_order_three {R : Type*} (P : R × R × R) :
    sigma (sigma (sigma P)) = P := by
  rcases P with ⟨X, Y, Z⟩
  rfl

/-- Target 3a: **Projective anti-symmetry (commutativity up to sign)**:
`hessAdd Q P = (-X3, -Y3, -Z3)` where `(X3, Y3, Z3) = hessAdd P Q`. -/
theorem hessAdd_antisymm {R : Type*} [CommRing R] (P Q : R × R × R) :
    hessAdd Q P = (-(hessAdd P Q).1, -(hessAdd P Q).2.1, -(hessAdd P Q).2.2) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Target 3b: **Cyclic equivariance of projective Hessian addition**:
`hessAdd (sigma P) (sigma Q) = sigma (sigma (hessAdd P Q))`, i.e., `(Z3, X3, Y3)`
(reflecting `sigma(P) = P + T3` with `3`-torsion `T3 = (-1 : 0 : 1)`, so
`(P + T3) + (Q + T3) = (P + Q) - T3 = sigma^2(P + Q)`). -/
theorem hessAdd_sigma_equiv {R : Type*} [CommRing R] (P Q : R × R × R) :
    hessAdd (sigma P) (sigma Q) = sigma (sigma (hessAdd P Q)) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd sigma
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Dual cyclic equivariance: `hessAdd (sigma (sigma P)) (sigma (sigma Q)) = sigma (hessAdd P Q)`. -/
theorem hessAdd_sigma2_equiv {R : Type*} [CommRing R] (P Q : R × R × R) :
    hessAdd (sigma (sigma P)) (sigma (sigma Q)) = sigma (hessAdd P Q) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd sigma
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Projective scaling homogeneity of `OnHessian` (degree 3) and `hessAdd` (bidegree `(2, 2)`). -/
theorem OnHessian_scale {R : Type*} [CommRing R] {d s : R} {P : R × R × R}
    (hP : OnHessian d P.1 P.2.1 P.2.2) :
    OnHessian d (projScale s P).1 (projScale s P).2.1 (projScale s P).2.2 := by
  rcases P with ⟨X, Y, Z⟩
  unfold OnHessian at hP ⊢
  unfold projScale
  dsimp only at hP ⊢
  calc
    (s * X) ^ 3 + (s * Y) ^ 3 + (s * Z) ^ 3 = s ^ 3 * (X ^ 3 + Y ^ 3 + Z ^ 3) := by ring
    _ = s ^ 3 * (3 * d * X * Y * Z) := by rw [hP]
    _ = 3 * d * (s * X) * (s * Y) * (s * Z) := by ring

theorem hessAdd_scale {R : Type*} [CommRing R] (s t : R) (P Q : R × R × R) :
    hessAdd (projScale s P) (projScale t Q) = projScale (s ^ 2 * t ^ 2) (hessAdd P Q) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd projScale
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Neutral element `O = (1 : -1 : 0)` lies on `H_d` for every `d` and acts as the right projective
identity `hessAdd (X, Y, Z) (1, -1, 0) = (-Z) • (X, Y, Z)`. -/
theorem hessNeutral_on_curve {R : Type*} [CommRing R] (d : R) :
    OnHessian d (1 : R) (-1) 0 := by
  unfold OnHessian
  ring

theorem hessAdd_neutral_right {R : Type*} [CommRing R] (X Y Z : R) :
    hessAdd (X, Y, Z) (1, -1, 0) = projScale (-Z) (X, Y, Z) := by
  unfold hessAdd projScale
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Negation `hessNeg (X, Y, Z) = (Y, X, Z)` is an involution preserving `OnHessian`,
satisfying the projective inverse law `hessAdd P (hessNeg P) = ((Y^3 - X^3)*Z) • (1, -1, 0)`
and exact projective homomorphism `hessAdd (hessNeg P) (hessNeg Q) = hessNeg (hessAdd P Q)`. -/
theorem hessNeg_preserves_OnHessian {R : Type*} [CommRing R] {d : R} {P : R × R × R}
    (hP : OnHessian d P.1 P.2.1 P.2.2) :
    OnHessian d (hessNeg P).1 (hessNeg P).2.1 (hessNeg P).2.2 := by
  rcases P with ⟨X, Y, Z⟩
  unfold OnHessian at hP ⊢
  unfold hessNeg
  dsimp only at hP ⊢
  calc
    Y ^ 3 + X ^ 3 + Z ^ 3 = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
    _ = 3 * d * X * Y * Z := hP
    _ = 3 * d * Y * X * Z := by ring

theorem hessNeg_involutive {R : Type*} (P : R × R × R) :
    hessNeg (hessNeg P) = P := by
  rcases P with ⟨X, Y, Z⟩
  rfl

theorem hessAdd_neg_self {R : Type*} [CommRing R] (X Y Z : R) :
    hessAdd (X, Y, Z) (hessNeg (X, Y, Z)) = projScale ((Y ^ 3 - X ^ 3) * Z) (1, -1, 0) := by
  unfold hessAdd hessNeg projScale
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem hessAdd_neg_equiv {R : Type*} [CommRing R] (P Q : R × R × R) :
    hessAdd (hessNeg P) (hessNeg Q) = hessNeg (hessAdd P Q) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  unfold hessAdd hessNeg
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Explicit `3`-torsion translation law: `T3 = (-1 : 0 : 1)` lies on `H_d` for every `d` and
`hessAdd (X, Y, Z) (-1, 0, 1) = (-Y) • sigma (X, Y, Z)`, explaining why `sigma` is translation by `T3`. -/
theorem hessT3_on_curve {R : Type*} [CommRing R] (d : R) :
    OnHessian d (-1 : R) 0 1 := by
  unfold OnHessian
  ring

theorem hessAdd_T3_eq_sigma {R : Type*} [CommRing R] (X Y Z : R) :
    hessAdd (X, Y, Z) (-1, 0, 1) = projScale (-Y) (sigma (X, Y, Z)) := by
  unfold hessAdd projScale sigma
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Joye–Quisquater unified projective doubling formula and curve soundness:
`hessDbl (X, Y, Z) = hessAdd (sigma (sigma P)) (sigma P) = (Y*(X^3 - Z^3), X*(Z^3 - Y^3), Z*(Y^3 - X^3))`
preserves `OnHessian` unconditionally over any `[CommRing R]`. -/
theorem hessDbl_formula {R : Type*} [CommRing R] (X Y Z : R) :
    hessDbl (X, Y, Z) =
      (Y * (X ^ 3 - Z ^ 3), X * (Z ^ 3 - Y ^ 3), Z * (Y ^ 3 - X ^ 3)) := by
  unfold hessDbl hessAdd sigma
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem hessDbl_sound {R : Type*} [CommRing R] {d : R} {P : R × R × R}
    (hP : OnHessian d P.1 P.2.1 P.2.2) :
    OnHessian d (hessDbl P).1 (hessDbl P).2.1 (hessDbl P).2.2 :=
  hessAdd_sound (sigma_preserves_OnHessian (sigma_preserves_OnHessian hP))
    (sigma_preserves_OnHessian hP)

end ECDLP.Hessian
