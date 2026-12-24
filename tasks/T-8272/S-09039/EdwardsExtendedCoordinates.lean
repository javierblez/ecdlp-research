import Mathlib.Tactic

/-!
# T-8272 companion: extended twisted Edwards coordinate homogeneity and negation invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R362`
proving `ECDLP.R362.H1`: for extended coordinates `(X:Y:Z:T)` satisfying
`X*Y = T*Z` and `Y^2 - X^2 = Z^2 + d*T^2`, the affine equation
`Z^2*(Y^2 - X^2) = Z^4 + d*X^2*Y^2` holds, and both relations plus the affine
equation are invariant under projective scaling `(X,Y,Z,T) -> (λX,λY,λZ,λT)`
and negation `(X,Y,Z,T) -> (-X,Y,Z,-T)`.
-/

namespace ECDLP.R362

/-- **T-8272 target theorem `ECDLP.R362.H1`**: affine equation, projective
scaling invariance, and negation invariance for extended twisted Edwards
coordinates. -/
theorem H1 {R : Type*} [CommRing R] (d X Y Z T lam : R)
    (hXY : X * Y = T * Z)
    (hE : Y ^ 2 - X ^ 2 = Z ^ 2 + d * T ^ 2) :
    Z ^ 2 * (Y ^ 2 - X ^ 2) = Z ^ 4 + d * X ^ 2 * Y ^ 2 ∧
    ((lam * X) * (lam * Y) = (lam * T) * (lam * Z) ∧
      (lam * Y) ^ 2 - (lam * X) ^ 2 =
        (lam * Z) ^ 2 + d * (lam * T) ^ 2 ∧
      (lam * Z) ^ 2 * ((lam * Y) ^ 2 - (lam * X) ^ 2) =
        (lam * Z) ^ 4 + d * (lam * X) ^ 2 * (lam * Y) ^ 2) ∧
    ((-X) * Y = (-T) * Z ∧
      Y ^ 2 - (-X) ^ 2 = Z ^ 2 + d * (-T) ^ 2 ∧
      Z ^ 2 * (Y ^ 2 - (-X) ^ 2) = Z ^ 4 + d * (-X) ^ 2 * Y ^ 2) := by
  have hAff : Z ^ 2 * (Y ^ 2 - X ^ 2) = Z ^ 4 + d * X ^ 2 * Y ^ 2 := by
    linear_combination Z ^ 2 * hE - d * (X * Y + T * Z) * hXY
  refine ⟨hAff, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination lam ^ 2 * hXY
  · linear_combination lam ^ 2 * hE
  · linear_combination lam ^ 4 * hAff
  · linear_combination -hXY
  · linear_combination hE
  · linear_combination hAff

/-- Affine twisted Edwards equation derived from extended coordinates. -/
theorem affine_equation {R : Type*} [CommRing R] (d X Y Z T : R)
    (hXY : X * Y = T * Z)
    (hE : Y ^ 2 - X ^ 2 = Z ^ 2 + d * T ^ 2) :
    Z ^ 2 * (Y ^ 2 - X ^ 2) = Z ^ 4 + d * X ^ 2 * Y ^ 2 :=
  (H1 d X Y Z T 0 hXY hE).1

/-- Projective scaling invariance of the extended coordinate relations. -/
theorem scaling_invariance {R : Type*} [CommRing R] (d X Y Z T lam : R)
    (hXY : X * Y = T * Z)
    (hE : Y ^ 2 - X ^ 2 = Z ^ 2 + d * T ^ 2) :
    (lam * X) * (lam * Y) = (lam * T) * (lam * Z) ∧
    (lam * Y) ^ 2 - (lam * X) ^ 2 = (lam * Z) ^ 2 + d * (lam * T) ^ 2 := by
  have h := (H1 d X Y Z T lam hXY hE).2.1
  exact ⟨h.1, h.2.1⟩

/-- Negation invariance `(X,Y,Z,T) -> (-X,Y,Z,-T)` of extended coordinates. -/
theorem negation_invariance {R : Type*} [CommRing R] (d X Y Z T : R)
    (hXY : X * Y = T * Z)
    (hE : Y ^ 2 - X ^ 2 = Z ^ 2 + d * T ^ 2) :
    (-X) * Y = (-T) * Z ∧
    Y ^ 2 - (-X) ^ 2 = Z ^ 2 + d * (-T) ^ 2 := by
  have h := (H1 d X Y Z T 0 hXY hE).2.2
  exact ⟨h.1, h.2.1⟩

end ECDLP.R362
