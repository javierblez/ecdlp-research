import Mathlib.Tactic

/-!
# T-8767 (`ECDLP.R1038.H1`): Tate normal form universal multiples and torsion loci

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R1038`.

Over any commutative ring `R`, for the Tate normal form
`E_{b,c} : y^2 + (1 - c)*x*y - b*y = x^3 - b*x^2` with negation
`tateNeg(x,y) = (x, -y - (1-c)*x + b)`:
- membership on `E_{b,c}` of `P=(0,0)`, `-P=(0,b)`, `[2]P=(b,b*c)`,
  `[-2]P=(b,0)`, `[3]P=(c,b-c)`, `[-3]P=(c,c^2)`;
- exact negation pairing of those six points;
- tangent/secant intersection factorizations at `y=0` and `y=c*x`;
- torsion-locus equivalences `X_1(4)`, `X_1(5)`, `X_1(6)`;
- packaged target theorem `ECDLP.R1038.H1`.
-/

namespace ECDLP.R1038

/-- Tate normal form curve `E_{b,c}`. -/
def tateE {R : Type*} [CommRing R] (b c x y : R) : Prop :=
  y ^ 2 + (1 - c) * x * y - b * y = x ^ 3 - b * x ^ 2

/-- Tate normal form negation. -/
def tateNeg {R : Type*} [CommRing R] (b c x y : R) : R × R :=
  (x, -y - (1 - c) * x + b)

theorem P_on {R : Type*} [CommRing R] (b c : R) : tateE b c 0 0 := by
  unfold tateE
  ring

theorem negP_on {R : Type*} [CommRing R] (b c : R) : tateE b c 0 b := by
  unfold tateE
  ring

theorem twoP_on {R : Type*} [CommRing R] (b c : R) :
    tateE b c b (b * c) := by
  unfold tateE
  ring

theorem negTwoP_on {R : Type*} [CommRing R] (b c : R) :
    tateE b c b 0 := by
  unfold tateE
  ring

theorem threeP_on {R : Type*} [CommRing R] (b c : R) :
    tateE b c c (b - c) := by
  unfold tateE
  ring

theorem negThreeP_on {R : Type*} [CommRing R] (b c : R) :
    tateE b c c (c ^ 2) := by
  unfold tateE
  ring

theorem neg_P {R : Type*} [CommRing R] (b c : R) :
    tateNeg b c 0 0 = (0, b) := by
  unfold tateNeg
  ring_nf

theorem neg_twoP {R : Type*} [CommRing R] (b c : R) :
    tateNeg b c b (b * c) = (b, 0) := by
  unfold tateNeg
  exact Prod.ext rfl (by ring)

theorem neg_threeP {R : Type*} [CommRing R] (b c : R) :
    tateNeg b c c (b - c) = (c, c ^ 2) := by
  unfold tateNeg
  exact Prod.ext rfl (by ring)

/-- Tangent line `y = 0` meets `E_{b,c}` in `x^3 - b*x^2 = x^2*(x-b)`. -/
theorem y_zero_factor {R : Type*} [CommRing R] (b x : R) :
    x ^ 3 - b * x ^ 2 = x ^ 2 * (x - b) := by
  ring

/-- Secant line `y = c*x` meets `E_{b,c}` with the exact factorization
`(c*x)^2 + (1-c)*x*(c*x) - b*(c*x) - (x^3 - b*x^2) = -x*(x-b)*(x-c)`. -/
theorem y_cx_factor {R : Type*} [CommRing R] (b c x : R) :
    (c * x) ^ 2 + (1 - c) * x * (c * x) - b * (c * x) -
        (x ^ 3 - b * x ^ 2) =
      -x * (x - b) * (x - c) := by
  ring

/-- `X_1(4)` locus: `[2]P = [-2]P` iff `b*c = 0` (equivalently `c = 0`
for nondegenerate `b`). -/
theorem twoP_eq_negTwoP_iff {R : Type*} [CommRing R] (b c : R) :
    (b, b * c) = (b, 0) ↔ b * c = 0 := by
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    simpa using hy
  · intro h
    ext
    · rfl
    · simpa using h

/-- `X_1(5)` locus: `[3]P = [-2]P` iff `c = b`. -/
theorem threeP_eq_negTwoP_iff {R : Type*} [CommRing R] (b c : R) :
    (c, b - c) = (b, 0) ↔ c = b := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    subst h
    exact Prod.ext rfl (by simp)

/-- `X_1(6)` locus: `[3]P = [-3]P` iff `b = c + c^2`. -/
theorem threeP_eq_negThreeP_iff {R : Type*} [CommRing R] (b c : R) :
    (c, b - c) = (c, c ^ 2) ↔ b = c + c ^ 2 := by
  constructor
  · intro h
    have hy := congrArg Prod.snd h
    linear_combination hy
  · intro h
    ext
    · rfl
    · rw [h]
      ring

/-- **T-8767 target theorem `ECDLP.R1038.H1`**: packaged membership,
negation pairing, secant/tangent factorizations, and `X_1(4)/X_1(5)/
X_1(6)` torsion-locus characterizations over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (b c : R) :
    (tateE b c 0 0 ∧ tateE b c 0 b ∧ tateE b c b (b * c) ∧
        tateE b c b 0 ∧ tateE b c c (b - c) ∧
        tateE b c c (c ^ 2)) ∧
      (tateNeg b c 0 0 = (0, b)) ∧
      (tateNeg b c b (b * c) = (b, 0)) ∧
      (tateNeg b c c (b - c) = (c, c ^ 2)) ∧
      (∀ x : R, x ^ 3 - b * x ^ 2 = x ^ 2 * (x - b)) ∧
      (∀ x : R, (c * x) ^ 2 + (1 - c) * x * (c * x) - b * (c * x) -
          (x ^ 3 - b * x ^ 2) = -x * (x - b) * (x - c)) ∧
      ((b, b * c) = (b, 0) ↔ b * c = 0) ∧
      ((c, b - c) = (b, 0) ↔ c = b) ∧
      ((c, b - c) = (c, c ^ 2) ↔ b = c + c ^ 2) := by
  refine ⟨⟨P_on b c, negP_on b c, twoP_on b c, negTwoP_on b c,
      threeP_on b c, negThreeP_on b c⟩,
    neg_P b c, neg_twoP b c, neg_threeP b c,
    y_zero_factor b, y_cx_factor b c,
    twoP_eq_negTwoP_iff b c, threeP_eq_negTwoP_iff b c,
    threeP_eq_negThreeP_iff b c⟩

end ECDLP.R1038
