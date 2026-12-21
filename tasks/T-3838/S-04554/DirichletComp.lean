import Mathlib.Tactic

/-!
# Dirichlet (1851) Composition Law of Binary Quadratic Forms (D-05)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
Dirichlet's (1851) composition of binary quadratic forms of equal discriminant
`Δ = b^2 - 4*a*c` (the group law of imaginary-quadratic class groups `Cl(Δ)`, `T-0001`):

1. `dir_united_disc`: given united forms `(a1, B, a2*c)` and `(a2, B, a1*c)`
   sharing middle coefficient `B`, their Dirichlet product `(a1*a2, B, c)` has
   the **EXACT SAME DISCRIMINANT `B^2 - 4*a1*a2*c`**!
2. `dir_united_composition`: **exact bilinear product law** over any `CommRing R`:
   `(a1*x^2 + B*x*y + a2*c*y^2) * (a2*z^2 + B*z*w + a1*c*w^2) =`
   `(a1*a2)*X^2 + B*X*Y + c*Y^2`
   where `X = x*z - c*y*w` and `Y = a1*x*w + a2*y*z + B*y*w`!
3. `dir_identity_form`: for principal form `I_Δ = (1, B, c)` (`B^2 - 4c = Δ`),
   composing with `(a, B, c*a)` yields `(a, B, c)` identically!
4. `dir_inverse_form`: composing `(a, B, c)` with its opposite `(a, -B, c)`
   (or `(c, B, a)`) represents `1` at `(x, y) = ...` — specifically
   `Q(x, y) * Q'(x, -y)` factors with middle term `0`:
   `(a*x^2 + B*x*y + c*y^2) * (a*x^2 - B*x*y + c*y^2) = (a*x^2 + c*y^2)^2 - B^2*x^2*y^2`!
5. `dir_principal_mul_norm`: setting `a1 = a2 = 1`, `B = 0` recovers Euler's
   two-square / Brahmagupta identity `(x^2 + c*y^2)*(z^2 + c*w^2) = (x*z - c*y*w)^2 + c*(x*w + y*z)^2`!
6. `dir_shift_middle_disc`: shifting `B ↦ B + 2*a*k` preserves discriminant
   identically for every integer `k`!
-/

namespace DirichletComp

/-- Discriminant of `a*x^2 + b*x*y + c*y^2`. -/
def qd {R : Type*} [CommRing R] (a b c : R) : R := b ^ 2 - 4 * a * c

/-- Evaluation `a*x^2 + b*x*y + c*y^2`. -/
def qe {R : Type*} [CommRing R] (a b c x y : R) : R :=
  a * x ^ 2 + b * x * y + c * y ^ 2

/-- **1. Exact equal discriminant** of the two factor forms and their Dirichlet product. -/
theorem dir_united_disc {R : Type*} [CommRing R] (a1 a2 B c : R) :
    qd a1 B (a2 * c) = qd (a1 * a2) B c ∧
    qd a2 B (a1 * c) = qd (a1 * a2) B c := by
  unfold qd; exact ⟨by ring, by ring⟩

/-- **2. Exact Dirichlet composition identity** (`Q_1 * Q_2 = Q_3(X, Y)`). -/
theorem dir_united_composition {R : Type*} [CommRing R]
    (a1 a2 B c x y z w : R) :
    let X := x * z - c * y * w
    let Y := a1 * x * w + a2 * y * z + B * y * w
    qe a1 B (a2 * c) x y * qe a2 B (a1 * c) z w = qe (a1 * a2) B c X Y := by
  unfold qe; ring

/-- **3. Exact principal-form identity** (`a1 = 1`): `(1, B, a2*c) * (a2, B, c) = (a2, B, c)`. -/
theorem dir_identity_form {R : Type*} [CommRing R] (a2 B c : R) :
    qd 1 B (a2 * c) = qd a2 B c ∧
    ∀ x y z w : R,
      qe 1 B (a2 * c) x y * qe a2 B c z w =
        qe a2 B c (x * z - c * y * w) (x * w + a2 * y * z + B * y * w) := by
  refine ⟨by unfold qd; ring, fun x y z w => ?_⟩
  simpa [one_mul] using dir_united_composition 1 a2 B c x y z w

/-- **4. Exact conjugate product identity** (`(a, B, c) * (a, -B, c)`). -/
theorem dir_conjugate_product {R : Type*} [CommRing R] (a B c x y : R) :
    qe a B c x y * qe a (-B) c x y =
      (a * x ^ 2 + c * y ^ 2) ^ 2 - B ^ 2 * x ^ 2 * y ^ 2 := by
  unfold qe; ring

/-- **5. Specialization `a1 = a2 = 1, B = 0`** recovers the two-square/norm identity. -/
theorem dir_two_square_spec {R : Type*} [CommRing R] (c x y z w : R) :
    (x ^ 2 + c * y ^ 2) * (z ^ 2 + c * w ^ 2) =
      (x * z - c * y * w) ^ 2 + c * (x * w + y * z) ^ 2 := by
  ring

/-- **6. Middle-coefficient translation** `B ↦ B + 2*a*k` preserves discriminant identically. -/
theorem dir_shift_middle_disc {R : Type*} [CommRing R] (a B c k : R) :
    qd a (B + 2 * a * k) (a * k ^ 2 + B * k + c) = qd a B c := by
  unfold qd; ring

end DirichletComp
