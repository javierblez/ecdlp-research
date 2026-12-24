import Mathlib.Tactic

/-!
# T-8293 companion: T_2 identity (1 : 0), negation-inversion, and squaring norm preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R397J0`.

Proves `ECDLP.R397J0.H3`:
1. Left identity: `t2Mul v (1, 0) (N, D) = (N, D)`.
2. Negation-inversion: `t2Mul v (N, D) (-N, D) = (-(N^2 - v * D^2), 0)` (which is
   projectively equivalent to `(1 : 0)` via cross-product `0 = 0` and nonzero scale
   `-(N^2 - v * D^2)` whenever `N^2 - v * D^2 ≠ 0`).
3. Squaring norm preservation: `(N^2 + v * D^2)^2 - v * (2 * N * D)^2 = (N^2 - v * D^2)^2`.

Companion theorems prove general Brahmagupta–Fibonacci norm multiplicativity for
`t2Mul`, projective equivalence `t2ProjEquiv`, and inductive norm preservation
`t2Norm v (t2Pow v p k) = (t2Norm v p)^k` for projective `T_2` exponentiation.
-/

namespace ECDLP.R397J0

/-- Projective `T_2` compressed multiplication:
`(N1 : D1) ★ (N2 : D2) = (N1 * N2 + v * D1 * D2 : N1 * D2 + D1 * N2)`. -/
def t2Mul {R : Type*} [CommRing R] (v : R) (p q : R × R) : R × R :=
  (p.1 * q.1 + v * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Projective `T_2` squaring: `(N : D)^2 = (N^2 + v * D^2 : 2 * N * D)`. -/
def t2Sq {R : Type*} [CommRing R] (v : R) (p : R × R) : R × R :=
  (p.1 ^ 2 + v * p.2 ^ 2, 2 * p.1 * p.2)

/-- Projective `T_2` norm polynomial `N^2 - v * D^2`. -/
def t2Norm {R : Type*} [CommRing R] (v : R) (p : R × R) : R :=
  p.1 ^ 2 - v * p.2 ^ 2

/-- Projective equivalence relation `(N1 : D1) ~ (N2 : D2) ↔ N1 * D2 = D1 * N2`. -/
def t2ProjEquiv {R : Type*} [CommRing R] (p q : R × R) : Prop :=
  p.1 * q.2 = p.2 * q.1

/-- **T-8293 target theorem `ECDLP.R397J0.H3`**: projective identity `(1 : 0)`,
negation-inversion `(N : D) ★ (-N : D) = (-(N^2 - v * D^2) : 0) ~ (1 : 0)`,
and squaring norm preservation `(N^2 + v * D^2)^2 - v * (2 * N * D)^2 = (N^2 - v * D^2)^2`. -/
theorem H3 {R : Type*} [CommRing R] (v N D : R) :
    t2Mul v (1, 0) (N, D) = (N, D) ∧
    t2Mul v (N, D) (-N, D) = (-(N ^ 2 - v * D ^ 2), 0) ∧
    t2ProjEquiv (t2Mul v (N, D) (-N, D)) (1, 0) ∧
    (N ^ 2 + v * D ^ 2) ^ 2 - v * (2 * N * D) ^ 2 = (N ^ 2 - v * D ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp only [t2Mul] <;> ring
  · apply Prod.ext <;> dsimp only [t2Mul] <;> ring
  · dsimp only [t2ProjEquiv, t2Mul]
    ring
  · ring

/-- Dedicated `t2Sq` agrees with `t2Mul p p`. -/
theorem t2Sq_eq_t2Mul_self {R : Type*} [CommRing R] (v : R) (p : R × R) :
    t2Sq v p = t2Mul v p p := by
  rcases p with ⟨N, D⟩
  apply Prod.ext <;> dsimp only [t2Sq, t2Mul] <;> ring

/-- General multiplicative norm preservation (Brahmagupta–Fibonacci identity):
`t2Norm v (t2Mul v p q) = t2Norm v p * t2Norm v q`. -/
theorem t2Norm_mul {R : Type*} [CommRing R] (v : R) (p q : R × R) :
    t2Norm v (t2Mul v p q) = t2Norm v p * t2Norm v q := by
  rcases p with ⟨N1, D1⟩
  rcases q with ⟨N2, D2⟩
  dsimp only [t2Norm, t2Mul]
  ring

/-- Squaring squares the projective norm: `t2Norm v (t2Sq v p) = (t2Norm v p)^2`. -/
theorem t2Norm_sq {R : Type*} [CommRing R] (v : R) (p : R × R) :
    t2Norm v (t2Sq v p) = (t2Norm v p) ^ 2 := by
  rw [t2Sq_eq_t2Mul_self, t2Norm_mul, sq]

/-- Recursive projective `T_2` exponentiation by `k : ℕ`. -/
def t2Pow {R : Type*} [CommRing R] (v : R) (p : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | k + 1 => t2Mul v (t2Pow v p k) p

/-- Inductive norm preservation under projective `T_2` exponentiation:
`t2Norm v (t2Pow v p k) = (t2Norm v p)^k`. -/
theorem t2Norm_pow {R : Type*} [CommRing R] (v : R) (p : R × R) :
    ∀ k : ℕ, t2Norm v (t2Pow v p k) = (t2Norm v p) ^ k
  | 0 => by dsimp only [t2Pow, t2Norm]; ring
  | k + 1 => by
    rw [t2Pow, t2Norm_mul, t2Norm_pow v p k, pow_succ]

end ECDLP.R397J0
