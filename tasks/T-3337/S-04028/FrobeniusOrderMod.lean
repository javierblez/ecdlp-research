import Mathlib.Tactic

/-!
# Frobenius Matrix Cayley-Hamilton, Extension-Field Trace Recurrence, and Sextic Twists (D-02)

Original Lean 4 + Mathlib formalization of Frobenius endomorphism matrix invariants
for elliptic curves over `F_p` (used in pairing-degree, twist-security, and CM order
analysis):

1. `frobenius_cayley_hamilton`: for any `2 × 2` matrix `M : Matrix (Fin 2) (Fin 2) R`
   over a `CommRing R`, `M ^ 2 - Matrix.trace M • M + Matrix.det M • 1 = 0`.
2. `frobenius_trace_recurrence`: defining `frobTrace M n = Matrix.trace (M ^ n)`,
   for every `n : ℕ`, `frobTrace M (n + 2) = frobTrace M 1 * frobTrace M (n + 1) - Matrix.det M * frobTrace M n`.
3. `frobTrace_base_values`: `frobTrace M 0 = 2`, `frobTrace M 2 = t^2 - 2*p`, and
   `frobTrace M 3 = t^3 - 3*p*t` (where `t = Matrix.trace M`, `p = Matrix.det M`).
4. `ext_field_order_k2_factor`: `#E(F_{p^2}) = p^2 + 1 - (t^2 - 2*p) = (p + 1 - t) * (p + 1 + t)`.
5. `quadratic_twist_sum_and_prod`: `(p + 1 - t) + (p + 1 + t) = 2 * (p + 1)` and
   `(p + 1 - t) * (p + 1 + t) = (p + 1)^2 - t^2`.
6. `sextic_twist_trace_sum_zero`: for the six `j = 0` sextic twists with traces
   `t, -t, u, -u, -(t+u), (t+u)` (corresponding to `a + bω` multiplied by `±1, ±ω, ±ω^2`),
   the sum of traces is `0` and the sum of the six group orders equals `6 * (p + 1)`.
-/

namespace FrobeniusOrderMod

/-- Extension-field Frobenius trace `t_n = tr(M^n)` of a `2 × 2` Frobenius matrix `M`. -/
def frobTrace {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : R :=
  Matrix.trace (M ^ n)

/-- **1. `2 × 2` Cayley-Hamilton identity** for Frobenius matrices over any `CommRing R`. -/
theorem frobenius_cayley_hamilton {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 - Matrix.trace M • M + Matrix.det M • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

/-- **2. Exact Lucas trace recurrence**: `t_{n+2} = t * t_{n+1} - p * t_n`. -/
theorem frobenius_trace_recurrence {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    frobTrace M (n + 2) =
      Matrix.trace M * frobTrace M (n + 1) - Matrix.det M * frobTrace M n := by
  have hch : M ^ 2 = Matrix.trace M • M - Matrix.det M • (1 : Matrix (Fin 2) (Fin 2) R) := by
    have h := frobenius_cayley_hamilton M
    calc M ^ 2 = (M ^ 2 - Matrix.trace M • M + Matrix.det M • 1) +
            (Matrix.trace M • M - Matrix.det M • 1) := by abel
      _ = 0 + (Matrix.trace M • M - Matrix.det M • 1) := by rw [h]
      _ = Matrix.trace M • M - Matrix.det M • 1 := by abel
  have hpow : M ^ (n + 2) =
      Matrix.trace M • M ^ (n + 1) - Matrix.det M • M ^ n := by
    rw [show n + 2 = 2 + n by omega, pow_add, hch, sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        one_mul, ← pow_succ']
  unfold frobTrace
  rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- **3. Base values `t_0 = 2`, `t_2 = t^2 - 2p`, `t_3 = t^3 - 3pt`**. -/
theorem frobTrace_base_values {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    let t := Matrix.trace M
    let p := Matrix.det M
    frobTrace M 0 = 2 ∧
    frobTrace M 1 = t ∧
    frobTrace M 2 = t ^ 2 - 2 * p ∧
    frobTrace M 3 = t ^ 3 - 3 * p * t := by
  dsimp only
  have h0 : frobTrace M 0 = 2 := by
    unfold frobTrace
    simp [Matrix.trace]
  have h1 : frobTrace M 1 = Matrix.trace M := by
    unfold frobTrace; simp
  have h2 : frobTrace M 2 = Matrix.trace M ^ 2 - 2 * Matrix.det M := by
    rw [frobenius_trace_recurrence M 0, h1, h0]; ring
  have h3 : frobTrace M 3 = Matrix.trace M ^ 3 - 3 * Matrix.det M * Matrix.trace M := by
    rw [frobenius_trace_recurrence M 1, h2, h1]; ring
  exact ⟨h0, h1, h2, h3⟩

/-- **4. Exact `#E(F_{p^2})` factorization**: `p^2 + 1 - (t^2 - 2p) = (p + 1 - t)(p + 1 + t)`. -/
theorem ext_field_order_k2_factor {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

/-- **5. Quadratic-twist order sum and product**. -/
theorem quadratic_twist_sum_and_prod {R : Type*} [CommRing R] (p t : R) :
    (p + 1 - t) + (p + 1 + t) = 2 * (p + 1) ∧
    (p + 1 - t) * (p + 1 + t) = (p + 1) ^ 2 - t ^ 2 := by
  constructor <;> ring

/-- **6. Sextic-twist trace sum and order sum** (`j = 0`, `D = -3`):
for `t_i = 2a_i - b_i` over the six `ℤ[ω]` units acting on `(a, b)`, the six traces are
`±(2a - b), ±(a - 2b), ±(a + b)`, summing to `0`, and the six orders sum to `6 * (p + 1)`. -/
theorem sextic_twist_trace_and_order_sum {R : Type*} [CommRing R] (p a b : R) :
    let t0 := 2 * a - b
    let t1 := -(a + b)
    let t2 := 2 * b - a
    (t0 + (-t0) + t1 + (-t1) + t2 + (-t2) = 0) ∧
    ((p + 1 - t0) + (p + 1 + t0) + (p + 1 - t1) + (p + 1 + t1) +
      (p + 1 - t2) + (p + 1 + t2) = 6 * (p + 1)) := by
  dsimp only
  constructor <;> ring

end FrobeniusOrderMod
