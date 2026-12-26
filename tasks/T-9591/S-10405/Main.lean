import Mathlib

namespace ECDLP.R1077

/-- Affine short-Weierstrass predicate `y² = x³ + a·x + b` over a field `K`. -/
def OnAff {K : Type*} [Field K] (a b X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 + a * X + b

/-- Projective short-Weierstrass predicate `Y²·Z = X³ + a·X·Z² + b·Z³`. -/
def OnProj {K : Type*} [Field K] (a b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- H2: the point at infinity `(0 : 1 : 0)` is the unique projective point with
`X = 0`; over a field the only root of `X³ = 0` is `X = 0`. -/
theorem H2 {K : Type*} [Field K] (a b X Y : K) :
    OnProj a b X Y 0 ↔ X = 0 := by
  constructor
  · intro h
    dsimp [OnProj] at h
    simp at h
    have h' : X ^ 3 = 0 := by simpa [eq_comm] using h
    by_contra hx
    exact (pow_ne_zero 3 hx) h'
  · intro h
    subst X
    dsimp [OnProj]
    ring

end ECDLP.R1077
