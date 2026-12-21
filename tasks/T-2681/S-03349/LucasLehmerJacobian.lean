import Mathlib

/-!
# Lucas-Lehmer (1930) Mersenne Recurrence, Baillie-PSW Lucas Norm Identity,
# & Jacobian Projective Weierstrass Doubling (Cohen-Miyaji-Ono 1998) in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical primality-testing algebraic
identities and the standard Jacobian projective elliptic-curve doubling law:

1. **Lucas-Lehmer (1930) Mersenne Primality Sequence**:
   - **Exact Algebraic Closed Form (`lucas_lehmer_closed_form`)**:
     over ANY `[CommRing R]` containing conjugates `(ω, ωbar)` with `ω + ωbar = 4` and
     `ω * ωbar = 1` (modeling `2 ± √3`), the recurrence `llSeq 0 = 4`, `llSeq (k + 1) = (llSeq k)^2 - 2`
     satisfies **`llSeq k = ω ^ (2 ^ k) + ωbar ^ (2 ^ k)`** for ALL `k : ℕ`!
   - **Order-`2^p` Divisibility Relation (`lucas_lehmer_half_power_eq`)**:
     `ω ^ (2 ^ (k + 1)) + 1 = ω ^ (2 ^ k) * llSeq k` (so `llSeq (p - 2) = 0` in `R` forces
     `ω ^ (2 ^ (p - 1)) = -1`, the exact algebraic core of Lucas-Lehmer!).

2. **Baillie-PSW (1980) Lucas Sequence `(U_n, V_n)` Identities**:
   - **Companion Relation (`lucasV_eq_two_U_succ_sub`)**:
     for `lucasU P Q` (`0, 1, P*U_{n+1} - Q*U_n`) and `lucasV P Q` (`2, P, P*V_{n+1} - Q*V_n`),
     `lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n` for ALL `n : ℕ`!
   - **Exact Quadratic-Norm Identity (`lucas_norm_identity`)**:
     over ANY `[CommRing R]`, **`(lucasV P Q n) ^ 2 - (P ^ 2 - 4 * Q) * (lucasU P Q n) ^ 2 = 4 * Q ^ n`**
     for ALL `n : ℕ`!

3. **Jacobian Projective Short-Weierstrass Coordinates (`Y^2 = X^3 + a*X*Z^4 + b*Z^6`, CMO 1998)**:
   - **Division-Free Jacobian Doubling Curve Closure (`jacobian_double_on_curve`)**:
     over ANY `[CommRing R]` (zero inversions, modeling secp256k1, NIST P-256, BN254, BLS12-381!),
     `M = 3*X1^2 + a*Z1^4`, `S = 4*X1*Y1^2`, `X3 = M^2 - 2*S`, `Y3 = M*(S - X3) - 8*Y1^4`, `Z3 = 2*Y1*Z1`
     SATISFIES **`Y3^2 = X3^3 + a * X3 * Z3^4 + b * Z3^6`** identically!
   - **Jacobian Projective Scaling Invariance (`jacobian_scale_invariant`)**:
     scaling `(X, Y, Z) ↦ (λ^2 * X, λ^3 * Y, λ * Z)` preserves `Y^2 = X^3 + a*X*Z^4 + b*Z^6`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace LucasLehmerJacobian

/-! ### Section 1: Lucas-Lehmer (1930) Mersenne Sequence -/

/-- Lucas-Lehmer sequence `s_0 = 4`, `s_{k+1} = s_k^2 - 2` over any `[CommRing R]`. -/
def llSeq {R : Type*} [CommRing R] : ℕ → R
  | 0 => 4
  | k + 1 => (llSeq k) ^ 2 - 2

/-- **Lucas-Lehmer Exact Conjugate Closed Form (`s_k = ω^(2^k) + ω̄^(2^k)`)**:
    in ANY `[CommRing R]` with `ω + ωbar = 4` and `ω * ωbar = 1` (modeling `2 ± √3`),
    `llSeq k = ω ^ (2 ^ k) + ωbar ^ (2 ^ k)` for ALL `k : ℕ`! -/
theorem lucas_lehmer_closed_form {R : Type*} [CommRing R] (ω ωbar : R)
    (hsum : ω + ωbar = 4) (hprod : ω * ωbar = 1) :
    ∀ k : ℕ, llSeq k = ω ^ (2 ^ k) + ωbar ^ (2 ^ k)
  | 0 => by simp [llSeq, hsum]
  | k + 1 => by
      simp only [llSeq, lucas_lehmer_closed_form ω ωbar hsum hprod k]
      have hpow : ∀ x : R, x ^ (2 ^ (k + 1)) = (x ^ (2 ^ k)) ^ 2 := fun x => by
        rw [pow_succ, pow_mul]
      have hmul : ω ^ (2 ^ k) * ωbar ^ (2 ^ k) = 1 := by
        rw [← mul_pow, hprod, one_pow]
      rw [hpow ω, hpow ωbar]
      linear_combination 2 * hmul

/-- **Lucas-Lehmer Half-Power Factor Identity (`ω^(2^(k+1)) + 1 = ω^(2^k) * s_k`)**:
    when `llSeq k = 0` in `R`, it follows immediately that `ω ^ (2 ^ (k + 1)) = -1`! -/
theorem lucas_lehmer_half_power_eq {R : Type*} [CommRing R] (ω ωbar : R)
    (hsum : ω + ωbar = 4) (hprod : ω * ωbar = 1) (k : ℕ) :
    ω ^ (2 ^ (k + 1)) + 1 = ω ^ (2 ^ k) * llSeq k := by
  rw [lucas_lehmer_closed_form ω ωbar hsum hprod k, pow_succ, pow_mul]
  have hmul : ω ^ (2 ^ k) * ωbar ^ (2 ^ k) = 1 := by
    rw [← mul_pow, hprod, one_pow]
  linear_combination -hmul

/-! ### Section 2: Baillie-PSW Lucas Sequence `(U_n, V_n)` Quadratic-Norm Identity -/

/-- Lucas sequence of the first kind `U_0 = 0, U_1 = 1, U_{n+2} = P * U_{n+1} - Q * U_n`. -/
def lucasU {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- Lucas sequence of the second kind `V_0 = 2, V_1 = P, V_{n+2} = P * V_{n+1} - Q * V_n`. -/
def lucasV {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

/-- **Lucas Companion Identity (`V_n = 2 * U_{n+1} - P * U_n`)**:
    holds for ALL `n : ℕ` over ANY `[CommRing R]`! -/
theorem lucasV_eq_two_U_succ_sub {R : Type*} [CommRing R] (P Q : R) :
    ∀ n : ℕ, lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n
  | 0 => by simp [lucasV, lucasU]
  | 1 => by simp [lucasV, lucasU]; ring
  | n + 2 => by
      have h1 := lucasV_eq_two_U_succ_sub P Q (n + 1)
      have h0 := lucasV_eq_two_U_succ_sub P Q n
      simp only [lucasV, lucasU] at h1 h0 ⊢
      linear_combination P * h1 - Q * h0

private lemma lucasU_cassini_norm {R : Type*} [CommRing R] (P Q : R) :
    ∀ n : ℕ, lucasU P Q (n + 1) ^ 2 - P * lucasU P Q (n + 1) * lucasU P Q n + Q * lucasU P Q n ^ 2 = Q ^ n
  | 0 => by simp [lucasU]
  | n + 1 => by
      have ih := lucasU_cassini_norm P Q n
      simp only [lucasU] at ih ⊢
      rw [pow_succ']
      linear_combination Q * ih

/-- **Baillie-PSW / Lucas Exact Quadratic-Norm Identity**:
    over ANY `[CommRing R]` and ALL `n : ℕ`,
    **`V_n ^ 2 - (P ^ 2 - 4 * Q) * U_n ^ 2 = 4 * Q ^ n`**! -/
theorem lucas_norm_identity {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q n ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q n ^ 2 = 4 * Q ^ n := by
  rw [lucasV_eq_two_U_succ_sub P Q n]
  linear_combination 4 * lucasU_cassini_norm P Q n

/-! ### Section 3: Jacobian Projective Short-Weierstrass Doubling (Cohen-Miyaji-Ono 1998) -/

/-- **Jacobian Projective Short-Weierstrass Doubling Curve Closure**:
    over ANY `[CommRing R]` (zero divisions!), if `(X1, Y1, Z1)` lies on
    `Y1^2 = X1^3 + a*X1*Z1^4 + b*Z1^6`, then the Jacobian doubled point
    `M = 3*X1^2 + a*Z1^4`, `S = 4*X1*Y1^2`, `X3 = M^2 - 2*S`, `Y3 = M*(S - X3) - 8*Y1^4`,
    `Z3 = 2*Y1*Z1` SATISFIES **`Y3^2 = X3^3 + a * X3 * Z3^4 + b * Z3^6`** identically! -/
theorem jacobian_double_on_curve {R : Type*} [CommRing R] (a b X1 Y1 Z1 : R)
    (h : Y1 ^ 2 = X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6) :
    let M := 3 * X1 ^ 2 + a * Z1 ^ 4
    let S := 4 * X1 * Y1 ^ 2
    let X3 := M ^ 2 - 2 * S
    let Y3 := M * (S - X3) - 8 * Y1 ^ 4
    let Z3 := 2 * Y1 * Z1
    Y3 ^ 2 = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
  dsimp only
  linear_combination (64 * Y1 ^ 6) * h

/-- **Jacobian Weighted Projective Scaling Invariance**:
    scaling `(X, Y, Z) ↦ (λ^2 * X, λ^3 * Y, λ * Z)` preserves `Y^2 = X^3 + a*X*Z^4 + b*Z^6`! -/
theorem jacobian_scale_invariant {R : Type*} [CommRing R] (a b X Y Z lam : R)
    (h : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 = (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 := by
  linear_combination lam ^ 6 * h

end LucasLehmerJacobian
