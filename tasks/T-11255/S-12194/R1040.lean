import Mathlib.Tactic

/-!
# R1040 Step 1: `G_6`-orbit ECDSA nonce-collision extraction
(`ECDLP.R1040.H1`)

## Target family

Prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `b ∈ F_p^*`, prime order `r = #E_b(F_p) > 3`,
cofactor `h = 1`, order-3 endomorphism `φ(x,y) = (β x, y)` where
`β^2 + β + 1 ≡ 0 (mod p)`, and `φ(P) = [λ]P` with
`λ^2 + λ + 1 ≡ 0 (mod r)`. The automorphism group is
`G_6 = ⟨-1, φ⟩ = {±1, ±φ, ±φ^2}`, acting on nonces by scalar multiplication
by `ε ∈ {±1, ±λ, ±λ^2}`.

## Hypotheses and proved extraction

Two ECDSA signing equations sharing the secret key `n mod r`:

* `r ∣ (s₁ k₁ - (z₁ + t₁ n))`;
* `r ∣ (s₂ k₂ - (z₂ + t₂ n))`;

together with a `G_6`-orbit nonce collision

* `r ∣ (k₂ - ε k₁)` for an `ε` in the `G_6` scalar orbit,

and an invertible collision determinant

* `r ∣ ((ε s₂ t₁ - s₁ t₂) Δ_inv - 1)`.

Then `H1` proves assembly-free key extraction:

* `r ∣ ((ε s₂ t₁ - s₁ t₂) n - (s₁ z₂ - ε s₂ z₁))`,
* `r ∣ ((s₁ z₂ - ε s₂ z₁) Δ_inv - n)`.

The divisibility argument is pure integer arithmetic and holds for every
integer modulus `r` and every integer `ε`; hence it applies in particular to
each of the six `G_6` orbit multipliers `{±1, ±λ, ±λ²}` on every curve in the
stated family.

Evidence status: **proved** algebraic extraction reduction (Lean 4, zero
`sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1040

/-- Parameters for the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` used in the R1040 scope. -/
structure CMCurveParams where
  p : Nat
  b : Nat
  r : Nat
  k : Nat
  c : Nat
  p_prime : Nat.Prime p
  b_ne_zero : b ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  p_eq : p + c = 2 ^ k
  p_mod3 : p % 3 = 1
  lambda : Nat
  lambda_root : (lambda ^ 2 + lambda + 1) % r = 0

/-- The six scalar multipliers in the automorphism group
`G_6 = ⟨-1, φ⟩` with `φ(P) = [λ]P`: `{±1, ±λ, ±λ²}`. -/
def G6ScalarOrbit (lam : Int) : List Int :=
  [1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)]

/-- `ECDLP.R1040.H1`: ECDSA nonce-collision extraction for a `G_6`-orbit
nonce relation (parameterized by `ε`) modulo `r`. -/
theorem H1 (r eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv : Int)
    (h1 : r ∣ s1 * k1 - (z1 + t1 * n))
    (h2 : r ∣ s2 * k2 - (z2 + t2 * n))
    (h3 : r ∣ k2 - eps * k1)
    (h4 : r ∣ (eps * s2 * t1 - s1 * t2) * dinv - 1) :
    r ∣ (eps * s2 * t1 - s1 * t2) * n - (s1 * z2 - eps * s2 * z1) ∧
      r ∣ (s1 * z2 - eps * s2 * z1) * dinv - n := by
  have hneg : r ∣ eps * k1 - k2 := by
    have h := dvd_neg.mpr h3
    have heq : -(k2 - eps * k1) = eps * k1 - k2 := by ring
    rwa [heq] at h
  have hterm1 : r ∣ s1 * s2 * (eps * k1 - k2) := by
    have h := dvd_mul_of_dvd_left hneg (s1 * s2)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hterm2 :
      r ∣ eps * s2 * (s1 * k1 - (z1 + t1 * n)) -
          s1 * (s2 * k2 - (z2 + t2 * n)) :=
    dvd_sub (dvd_mul_of_dvd_right h1 (eps * s2))
      (dvd_mul_of_dvd_right h2 s1)
  have hA :
      r ∣ (eps * s2 * t1 - s1 * t2) * n -
          (s1 * z2 - eps * s2 * z1) := by
    have hsub := dvd_sub hterm1 hterm2
    have heq :
        s1 * s2 * (eps * k1 - k2) -
            (eps * s2 * (s1 * k1 - (z1 + t1 * n)) -
              s1 * (s2 * k2 - (z2 + t2 * n))) =
          (eps * s2 * t1 - s1 * t2) * n -
            (s1 * z2 - eps * s2 * z1) := by ring
    rwa [heq] at hsub
  refine ⟨hA, ?_⟩
  have hprod :
      r ∣ ((eps * s2 * t1 - s1 * t2) * dinv - 1) * n :=
    dvd_mul_of_dvd_left h4 n
  have hAprod :
      r ∣ ((eps * s2 * t1 - s1 * t2) * n -
          (s1 * z2 - eps * s2 * z1)) * dinv :=
    dvd_mul_of_dvd_left hA dinv
  have hsub := dvd_sub hprod hAprod
  have heq :
      ((eps * s2 * t1 - s1 * t2) * dinv - 1) * n -
          ((eps * s2 * t1 - s1 * t2) * n -
            (s1 * z2 - eps * s2 * z1)) * dinv =
        (s1 * z2 - eps * s2 * z1) * dinv - n := by ring
  rwa [heq] at hsub

/-- Alias `main` for `ECDLP.R1040.H1`. -/
theorem main (r eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv : Int)
    (h1 : r ∣ s1 * k1 - (z1 + t1 * n))
    (h2 : r ∣ s2 * k2 - (z2 + t2 * n))
    (h3 : r ∣ k2 - eps * k1)
    (h4 : r ∣ (eps * s2 * t1 - s1 * t2) * dinv - 1) :
    r ∣ (eps * s2 * t1 - s1 * t2) * n - (s1 * z2 - eps * s2 * z1) ∧
      r ∣ (s1 * z2 - eps * s2 * z1) * dinv - n :=
  H1 r eps s1 s2 t1 t2 z1 z2 k1 k2 n dinv h1 h2 h3 h4

end R1040
end ECDLP
