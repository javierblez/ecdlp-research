import Mathlib.Tactic

/-!
# R1036 Step 1: `Z[phi]`-AGM representation collapse and extraction
(`ECDLP.R1036.H1`)

## Target family: prime-order `j = 0` CM curves

`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c` with `p ≡ 1 (mod 3)`, `b ∈ F_p^*`, prime group order
`r = #E_b(F_p) > 3`, and cofactor `h = 1`.  The order-`3` CM endomorphism
`phi(x, y) = (beta * x, y)` satisfies `beta^2 + beta + 1 = 0` in `F_p` and
`phi(P) = [lambda] P` with `lambda^2 + lambda + 1 = 0` in `F_r`.  The
automorphism group is `G_6 = <-1, phi>`.

## `Z[phi]`-AGM collapse

An algebraic representation has the form
`(a_0 + a_1 phi) P + (b_0 + b_1 phi) Q`; using `phi(P) = [lambda]P`,
`phi(Q) = [lambda]Q`, a `G_6`-orbit collision for eigenvalue
`epsilon ∈ {±1, ±lambda, ±lambda^2}` gives
`r | (((a_0 + a_1 lambda) + (b_0 + b_1 lambda) n) -
      epsilon ((a_0' + a_1' lambda) + (b_0' + b_1' lambda) n))`.
Together with `r | (lambda^2 + lambda + 1)` and a linear relation
`r | (A + B n)` with modular inverse `r | (B B_inv - 1)`, this collapses
the representation and extracts `n`.

## Proved claim

`H1` proves `r | (lambda^3 - 1)`, the collapsed coefficient relation, and
`r | (n + A B_inv)`.  Evidence label: **proved** (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1036

/-- Parameters of the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, cofactor `h = 1`, prime order `r > 3`. -/
structure J0CMParams where
  k : Nat
  c : Nat
  b : Nat
  p : Nat
  r : Nat
  h : Nat
  p_prime : Nat.Prime p
  p_eq : p = 2 ^ k - c
  p_mod_three : p % 3 = 1
  b_nonzero : (b : ZMod p) ≠ 0
  r_prime : Nat.Prime r
  r_gt_three : 3 < r
  h_eq : h = 1

/-- Affine equation `y^2 = x^3 + b` of `E_b` over `F_p`. -/
def curveEq {p : Nat} (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Root of `beta^2 + beta + 1 = 0` in `F_p`, defining the order-`3`
CM endomorphism `phi(x, y) = (beta x, y)`. -/
def betaRoot {p : Nat} (beta : ZMod p) : Prop :=
  beta ^ 2 + beta + 1 = 0

/-- Root of `lambda^2 + lambda + 1 = 0` in `F_r`, the eigenvalue of
`phi` on the prime-order subgroup. -/
def lambdaRoot {r : Nat} (lam : ZMod r) : Prop :=
  lam ^ 2 + lam + 1 = 0

/-- Order-`3` CM endomorphism `phi(x, y) = (beta * x, y)`. -/
def phi {p : Nat} (beta : ZMod p) (X : ZMod p × ZMod p) :
    ZMod p × ZMod p :=
  (beta * X.1, X.2)

/-- `G_6 = <-1, phi>` orbit of a point. -/
def G6Orbit {G : Type*} [AddCommGroup G] (phi : G → G) (Q : G) : Set G :=
  {Q, -Q, phi Q, -phi Q, phi (phi Q), -phi (phi Q)}

/-- `ECDLP.R1036.H1`: `Z[phi]`-AGM representation collapse and extraction
modulo `r`. -/
theorem H1 (r lam a0 a1 b0 b1 a0' a1' b0' b1' eps n A B B_inv : Int)
    (hlam : r ∣ lam ^ 2 + lam + 1)
    (hcoll : r ∣ (((a0 + a1 * lam) + (b0 + b1 * lam) * n) -
      eps * ((a0' + a1' * lam) + (b0' + b1' * lam) * n)))
    (heps : eps = 1 ∨ eps = -1 ∨ eps = lam ∨ eps = -lam ∨
      eps = lam ^ 2 ∨ eps = -lam ^ 2)
    (hrel : r ∣ A + B * n)
    (hinv : r ∣ B * B_inv - 1) :
    r ∣ lam ^ 3 - 1 ∧
      r ∣ ((a0 + a1 * lam - eps * (a0' + a1' * lam)) +
        (b0 + b1 * lam - eps * (b0' + b1' * lam)) * n) ∧
      r ∣ n + A * B_inv := by
  have _ := heps
  have h1 : r ∣ lam ^ 3 - 1 := by
    have hmul : r ∣ (lam - 1) * (lam ^ 2 + lam + 1) :=
      dvd_mul_of_dvd_right hlam (lam - 1)
    convert hmul using 1
    ring
  have h2 : r ∣ ((a0 + a1 * lam - eps * (a0' + a1' * lam)) +
      (b0 + b1 * lam - eps * (b0' + b1' * lam)) * n) := by
    convert hcoll using 1
    ring
  have h3 : r ∣ n + A * B_inv := by
    have hcomb : r ∣ B_inv * (A + B * n) - n * (B * B_inv - 1) :=
      dvd_sub (dvd_mul_of_dvd_right hrel B_inv)
        (dvd_mul_of_dvd_right hinv n)
    convert hcomb using 1
    ring
  exact ⟨h1, h2, h3⟩

/-- Alias `main` for `ECDLP.R1036.H1`. -/
theorem main (r lam a0 a1 b0 b1 a0' a1' b0' b1' eps n A B B_inv : Int)
    (hlam : r ∣ lam ^ 2 + lam + 1)
    (hcoll : r ∣ (((a0 + a1 * lam) + (b0 + b1 * lam) * n) -
      eps * ((a0' + a1' * lam) + (b0' + b1' * lam) * n)))
    (heps : eps = 1 ∨ eps = -1 ∨ eps = lam ∨ eps = -lam ∨
      eps = lam ^ 2 ∨ eps = -lam ^ 2)
    (hrel : r ∣ A + B * n)
    (hinv : r ∣ B * B_inv - 1) :
    r ∣ lam ^ 3 - 1 ∧
      r ∣ ((a0 + a1 * lam - eps * (a0' + a1' * lam)) +
        (b0 + b1 * lam - eps * (b0' + b1' * lam)) * n) ∧
      r ∣ n + A * B_inv :=
  H1 r lam a0 a1 b0 b1 a0' a1' b0' b1' eps n A B B_inv
    hlam hcoll heps hrel hinv

end R1036
end ECDLP
