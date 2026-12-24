import Mathlib.Tactic

/-!
# T-8292 companion: T_2 compressed projective group law and associativity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R397J0`.

Proves `ECDLP.R397J0.H2`:
1. Over any commutative ring `R` with `w^2 = v`,
   `(c1 + w) * (c2 + w) = (c1 * c2 + v) + (c1 + c2) * w` and
   `(c1 - w) * (c2 - w) = (c1 * c2 + v) - (c1 + c2) * w`
   (plus the explicit polynomial congruence modulo `w^2 - v`).
2. Exact associativity of the projective `T_2` compressed group law
   `t2Mul v (N1, D1) (N2, D2) = (N1 * N2 + v * D1 * D2, N1 * D2 + D1 * N2)`.

Companion theorems also prove commutativity, identity `(1, 0)`, projective
inverse `(N, -D)` producing `(N^2 - v * D^2, 0)`, bilinear scaling homogeneity,
and projective Cayley homomorphism compatibility.
-/

namespace ECDLP.R397J0

/-- Projective `T_2` compressed group law:
`(N1 : D1) ★ (N2 : D2) = (N1 * N2 + v * D1 * D2 : N1 * D2 + D1 * N2)`. -/
def t2Mul {R : Type*} [CommRing R] (v : R) (p q : R × R) : R × R :=
  (p.1 * q.1 + v * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- **T-8292 target theorem `ECDLP.R397J0.H2`**: quadratic-extension product
identities modulo `w^2 - v` and exact associativity of the projective `T_2`
compressed group law. -/
theorem H2 {R : Type*} [CommRing R] (v c1 c2 w : R)
    (hw : w ^ 2 = v)
    (p q r : R × R) :
    (c1 + w) * (c2 + w) = (c1 * c2 + v) + (c1 + c2) * w ∧
    (c1 - w) * (c2 - w) = (c1 * c2 + v) - (c1 + c2) * w ∧
    t2Mul v (t2Mul v p q) r = t2Mul v p (t2Mul v q r) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hw
  · linear_combination hw
  · rcases p with ⟨N1, D1⟩
    rcases q with ⟨N2, D2⟩
    rcases r with ⟨N3, D3⟩
    apply Prod.ext <;> dsimp only [t2Mul] <;> ring

/-- Explicit polynomial remainder modulo `w^2 - v` (without assuming `w^2 = v`). -/
theorem t2_poly_mod_w2_sub_v {R : Type*} [CommRing R] (v c1 c2 w : R) :
    (c1 + w) * (c2 + w) - ((c1 * c2 + v) + (c1 + c2) * w) = w ^ 2 - v ∧
    (c1 - w) * (c2 - w) - ((c1 * c2 + v) - (c1 + c2) * w) = w ^ 2 - v := by
  constructor <;> ring

/-- Exact commutativity of `t2Mul`. -/
theorem t2Mul_comm {R : Type*} [CommRing R] (v : R) (p q : R × R) :
    t2Mul v p q = t2Mul v q p := by
  rcases p with ⟨N1, D1⟩
  rcases q with ⟨N2, D2⟩
  apply Prod.ext <;> dsimp only [t2Mul] <;> ring

/-- Exact left and right identity `(1 : 0)` (representing `1 ∈ G_{Phi_6}`). -/
theorem t2Mul_identity {R : Type*} [CommRing R] (v : R) (p : R × R) :
    t2Mul v (1, 0) p = p ∧ t2Mul v p (1, 0) = p := by
  rcases p with ⟨N, D⟩
  constructor <;> (apply Prod.ext <;> dsimp only [t2Mul] <;> ring)

/-- Projective inverse: `(N : D) ★ (N : -D) = (N^2 - v * D^2 : 0)`. -/
theorem t2Mul_inverse {R : Type*} [CommRing R] (v N D : R) :
    t2Mul v (N, D) (N, -D) = (N ^ 2 - v * D ^ 2, 0) := by
  apply Prod.ext <;> dsimp only [t2Mul] <;> ring

/-- Projective scaling homogeneity of `t2Mul`. -/
theorem t2Mul_homogeneous {R : Type*} [CommRing R] (v lam mu N1 D1 N2 D2 : R) :
    t2Mul v (lam * N1, lam * D1) (mu * N2, mu * D2) =
      (lam * mu * (t2Mul v (N1, D1) (N2, D2)).1,
       lam * mu * (t2Mul v (N1, D1) (N2, D2)).2) := by
  apply Prod.ext <;> dsimp only [t2Mul] <;> ring

/-- Projective Cayley homomorphism: `(N1 ± D1*w)*(N2 ± D2*w) = N3 ± D3*w` when `w^2 = v`. -/
theorem t2Mul_cayley_hom {R : Type*} [CommRing R] (v w N1 D1 N2 D2 : R)
    (hw : w ^ 2 = v) :
    let res := t2Mul v (N1, D1) (N2, D2)
    (N1 + D1 * w) * (N2 + D2 * w) = res.1 + res.2 * w ∧
    (N1 - D1 * w) * (N2 - D2 * w) = res.1 - res.2 * w := by
  intro res
  dsimp only [res, t2Mul]
  constructor
  · linear_combination D1 * D2 * hw
  · linear_combination D1 * D2 * hw

end ECDLP.R397J0
