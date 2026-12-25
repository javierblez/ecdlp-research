import Mathlib.Tactic

/-!
# T-9163 (`ECDLP.R393.H3`): Miller Support Vanishing, Negation Symmetry & Denominator Elimination

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings and fields.

Proves:
1. Support vanishing `L_{P,Q}(P) = 0`, `L_{P,Q}(Q) = 0`, `L_{P,P}(P) = 0`;
2. Negation symmetries `L_{P,Q}(-T) = -L_{-P,-Q}(T)` and `L_{P,P}(-T) = -L_conj(T)`
   (with exact raw-substitution identity `L_{P,P}(-T) = L_{-P,-P}^raw(T)` due to the
   denominator sign flip `2*y1 -> -2*y1`, and exact Field affine symmetries
   `l_{P,Q}(-T) = -l_{-P,-Q}(T)` and `l_{P,P}(-T) = -l_{-P,-P}(T)`);
3. Algebraic even-embedding-degree denominator elimination: any base-field factor `c`
   satisfying `c^(p - 1) = 1` disappears under final exponentiation by `m * (p - 1)`.
-/

namespace ECDLP.R393

/-- Cleared-denominator Miller chord line `L_{P,Q}(T) = (x2 - x1)*(yT - y1) - (y2 - y1)*(xT - x1)`. -/
def symChord {R : Type*} [CommRing R] (x1 y1 x2 y2 xT yT : R) : R :=
  (x2 - x1) * (yT - y1) - (y2 - y1) * (xT - x1)

/-- Cleared-denominator Miller tangent line `L_{P,P}(T) = 2*y1*(yT - y1) - (3*x1^2 + a)*(xT - x1)`. -/
def symTangent {R : Type*} [CommRing R] (a x1 y1 xT yT : R) : R :=
  2 * y1 * (yT - y1) - (3 * x1 ^ 2 + a) * (xT - x1)

/-- Common-denominator cleared tangent line at `-P` (`2*y1 * l_{-P,-P}(T)`):
`L_conj(T) = 2*y1*(yT + y1) + (3*x1^2 + a)*(xT - x1)`. -/
def symTangentConj {R : Type*} [CommRing R] (a x1 y1 xT yT : R) : R :=
  2 * y1 * (yT + y1) + (3 * x1 ^ 2 + a) * (xT - x1)

/-- Field-level affine Miller chord line `l_{P,Q}(T)`. -/
def symAffineChord {K : Type*} [Field K] (x1 y1 x2 y2 xT yT : K) : K :=
  (yT - y1) - ((y2 - y1) / (x2 - x1)) * (xT - x1)

/-- Field-level affine Miller tangent line `l_{P,P}(T)`. -/
def symAffineTangent {K : Type*} [Field K] (a x1 y1 xT yT : K) : K :=
  (yT - y1) - ((3 * x1 ^ 2 + a) / (2 * y1)) * (xT - x1)

/-- **`ECDLP.R393.H3`**: Over any commutative ring `R`, Miller chord and tangent
lines vanish on their defining support points and satisfy exact negation symmetries:
- `L_{P,Q}(P) = 0`, `L_{P,Q}(Q) = 0`, `L_{P,P}(P) = 0`;
- `L_{P,Q}(-T) = -L_{-P,-Q}(T)`;
- `L_{P,P}(-T) = -L_conj(T)` (the common-denominator form of `L_{P,P}(-T) = -L_{-P,-P}(T)`)
  and `L_{P,P}(-T) = L_{-P,-P}^raw(T)` when `y1 -> -y1` also negates the denominator `2*y1`. -/
theorem H3 {R : Type*} [CommRing R] (a x1 y1 x2 y2 xT yT : R) :
    symChord x1 y1 x2 y2 x1 y1 = 0 ∧
    symChord x1 y1 x2 y2 x2 y2 = 0 ∧
    symTangent a x1 y1 x1 y1 = 0 ∧
    symChord x1 y1 x2 y2 xT (-yT) = -symChord x1 (-y1) x2 (-y2) xT yT ∧
    symTangent a x1 y1 xT (-yT) = -symTangentConj a x1 y1 xT yT ∧
    symTangent a x1 y1 xT (-yT) = symTangent a x1 (-y1) xT yT := by
  simp only [symChord, symTangent, symTangentConj]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Field-level affine negation symmetries: over any field `K`, BOTH affine chord
and affine tangent lines satisfy the exact sign-flip identity `l(-T) = -l_{-}(T)`
unconditionally (for tangent, the denominator `2*y1 -> -2*y1` cancels inside the slope). -/
theorem H3_affine_negation {K : Type*} [Field K] (a x1 y1 x2 y2 xT yT : K) :
    symAffineChord x1 y1 x2 y2 xT (-yT) = -symAffineChord x1 (-y1) x2 (-y2) xT yT ∧
    symAffineTangent a x1 y1 xT (-yT) = -symAffineTangent a x1 (-y1) xT yT := by
  simp only [symAffineChord, symAffineTangent]
  constructor
  · have hnum : -y2 - -y1 = -(y2 - y1) := by ring
    rw [hnum, neg_div]
    ring
  · have hden : 2 * -y1 = -(2 * y1) := by ring
    rw [hden, div_neg]
    ring

/-- Algebraic denominator elimination over any commutative ring `R`: if a base-field
factor `c` satisfies `c ^ d = 1` (e.g. `c ∈ F_p^*` with `d = p - 1`), then
multiplying by `c` leaves `(f * c) ^ (m * d) = f ^ (m * d)` unchanged. -/
theorem H3_denom_elim_mul {R : Type*} [CommRing R] (f c : R) (m d : ℕ)
    (hc : c ^ d = 1) :
    (f * c) ^ (m * d) = f ^ (m * d) := by
  rw [mul_pow, mul_comm m d, pow_mul c d m, hc, one_pow, mul_one]

/-- Field-level denominator elimination for vertical-line quotients `f / c`:
if `c ^ d = 1` (e.g. `v_R(T) = x_T - x_R ∈ F_p^*` with `d = p - 1` and
`m = (p + 1) / r` for embedding degree `k = 2`), then `(f / c) ^ (m * d) = f ^ (m * d)`. -/
theorem H3_denom_elim_div {K : Type*} [Field K] (f c : K) (m d : ℕ)
    (hc : c ^ d = 1) :
    (f / c) ^ (m * d) = f ^ (m * d) := by
  rw [div_pow, mul_comm m d, pow_mul c d m, hc, one_pow, div_one]

end ECDLP.R393
