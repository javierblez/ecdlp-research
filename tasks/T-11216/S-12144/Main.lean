import Mathlib

/-!
# `ECDLP.R1038.H1`: `G_6`-equivariant Schnorr special-soundness extraction

## Curve family and formal context

Target family: prime-order `j = 0` CM curves

  `E_b / F_p : y^2 = x^3 + b`  (`a = 0`, `b != 0`),

over pseudo-Mersenne primes `p = 2^k - c` with `p ≡ 1 (mod 3)`, prime group
order `r = #E_b(F_p) > 3`, cofactor `h = 1`, and the order-`3` endomorphism

  `phi(x, y) = (beta * x, y)`,  `beta^2 + beta + 1 = 0` in `F_p`,

which acts as `phi(P) = [lambda] P` with `lambda^2 + lambda + 1 = 0` in
`F_r`.  The automorphism group is `G_6 = <-1, phi>` of order `6`, so the
`G_6`-orbit eigenvalues on the prime-order subgroup are

  `{1, -1, lambda, -lambda, lambda^2, -lambda^2}`
  ` = {1, -1, lambda, -lambda, -(lambda + 1), lambda + 1}` modulo `r`.

## Statement

For an accepting Schnorr transcript `(R, e_1, s_1)` with nonce `k` and secret
`n`, and a `G_6`-orbit transcript `(eps * R, e_2, s_2)` for an integer
eigenvalue `eps`, the transcript equations are

  `r | (s_1 - (k + e_1 * n))`
  `r | (s_2 - (eps * k + e_2 * n))`.

If the orbit challenge difference `e_2 - eps * e_1` is invertible modulo `r`
with inverse `Delta_inv`,

  `r | ((e_2 - eps * e_1) * Delta_inv - 1)`,

then special-soundness extraction yields the witness `n` modulo `r`:

* `r | ((s_2 - eps * s_1) - (e_2 - eps * e_1) * n)` (the difference of the
  two transcript equations after cancelling the nonce `k`), and
* `r | ((s_2 - eps * s_1) * Delta_inv - n)` (division by the invertible
  challenge difference).

The proof is pure integer divisibility (`Int`), uses zero `sorry` and no
custom axioms, and applies to every `G_6`-orbit eigenvalue `eps`, including
all six eigenvalues `±1, ±lambda, ±lambda^2`.
-/

namespace ECDLP
namespace R1038

/-- `ECDLP.R1038.H1` for an arbitrary integer `G_6`-orbit eigenvalue `eps`.
All variables are integers; divisibility is integer divisibility, which is
equivalent to congruences modulo the prime order `r`. -/
theorem H1 (r eps n k e1 e2 s1 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : r ∣ s2 - (eps * k + e2 * n))
    (h3 : r ∣ (e2 - eps * e1) * dinv - 1) :
    r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
      r ∣ (s2 - eps * s1) * dinv - n := by
  have hdiff : r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n := by
    have hlin :
        (s2 - (eps * k + e2 * n)) - eps * (s1 - (k + e1 * n)) =
          (s2 - eps * s1) - (e2 - eps * e1) * n := by
      ring
    have hd : r ∣ (s2 - (eps * k + e2 * n)) - eps * (s1 - (k + e1 * n)) :=
      dvd_sub h2 (dvd_mul_of_dvd_right h1 eps)
    rwa [hlin] at hd
  refine ⟨hdiff, ?_⟩
  have hid :
      (s2 - eps * s1) * dinv - n =
        ((s2 - eps * s1) - (e2 - eps * e1) * n) * dinv +
          n * ((e2 - eps * e1) * dinv - 1) := by
    ring
  have hcomb :
      r ∣ ((s2 - eps * s1) - (e2 - eps * e1) * n) * dinv +
          n * ((e2 - eps * e1) * dinv - 1) :=
    dvd_add (dvd_mul_of_dvd_left hdiff dinv) (dvd_mul_of_dvd_right h3 n)
  rwa [← hid] at hcomb

/-- The six integer representatives of the `G_6 = <-1, phi>` orbit
eigenvalues: `±1`, `±lambda`, and `±lambda^2`. -/
def G6Eigenvalues (lam : Int) : List Int :=
  [1, -1, lam, -lam, lam * lam, -(lam * lam)]

/-- Under `r | (lambda^2 + lambda + 1)`, the square eigenvalue satisfies the
Eisenstein relation `lambda^2 ≡ -(lambda + 1) (mod r)`, which identifies the
six-element list with `{±1, ±lambda, ±(lambda + 1)}`. -/
theorem G6_eigenvalue_square_relation (r lam : Int)
    (hlam : r ∣ lam ^ 2 + lam + 1) :
    r ∣ (lam * lam) - (-(lam + 1)) := by
  have h : (lam * lam) - (-(lam + 1)) = lam ^ 2 + lam + 1 := by ring
  rw [h]
  exact hlam

/-- Every `G_6`-orbit eigenvalue in `G6Eigenvalues lam` satisfies the
extraction conclusions whenever the Schnorr hypotheses hold at that
eigenvalue.  This explicitly covers all six eigenvalues
`±1, ±lambda, ±lambda^2`. -/
theorem H1_all_G6_eigenvalues (r lam n k e1 e2 s1 s2 dinv : Int)
    (hlam : r ∣ lam ^ 2 + lam + 1)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : ∀ eps ∈ G6Eigenvalues lam, r ∣ s2 - (eps * k + e2 * n))
    (h3 : ∀ eps ∈ G6Eigenvalues lam,
      r ∣ (e2 - eps * e1) * dinv - 1) :
    ∀ eps ∈ G6Eigenvalues lam,
      r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
        r ∣ (s2 - eps * s1) * dinv - n := by
  have _ := hlam
  intro eps heps
  exact H1 r eps n k e1 e2 s1 s2 dinv h1 (h2 eps heps) (h3 eps heps)

/-- Alias for `H1` with the squared `G_6` eigenvalue `lambda * lambda`
spelled out as `lamSq`. -/
theorem H1_proof (r eps n k e1 e2 s1 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : r ∣ s2 - (eps * k + e2 * n))
    (h3 : r ∣ (e2 - eps * e1) * dinv - 1) :
    r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
      r ∣ (s2 - eps * s1) * dinv - n :=
  H1 r eps n k e1 e2 s1 s2 dinv h1 h2 h3

/-- Compatibility alias `main`. -/
theorem main (r eps n k e1 e2 s1 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : r ∣ s2 - (eps * k + e2 * n))
    (h3 : r ∣ (e2 - eps * e1) * dinv - 1) :
    r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
      r ∣ (s2 - eps * s1) * dinv - n :=
  H1 r eps n k e1 e2 s1 s2 dinv h1 h2 h3

/-- Verified bundle alias. -/
theorem R1038_verified (r eps n k e1 e2 s1 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : r ∣ s2 - (eps * k + e2 * n))
    (h3 : r ∣ (e2 - eps * e1) * dinv - 1) :
    r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
      r ∣ (s2 - eps * s1) * dinv - n :=
  H1 r eps n k e1 e2 s1 s2 dinv h1 h2 h3

end R1038
end ECDLP

/-- Top-level alias for `ECDLP.R1038.H1`. -/
theorem ECDLP_R1038_H1 (r eps n k e1 e2 s1 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + e1 * n))
    (h2 : r ∣ s2 - (eps * k + e2 * n))
    (h3 : r ∣ (e2 - eps * e1) * dinv - 1) :
    r ∣ (s2 - eps * s1) - (e2 - eps * e1) * n ∧
      r ∣ (s2 - eps * s1) * dinv - n :=
  ECDLP.R1038.H1 r eps n k e1 e2 s1 s2 dinv h1 h2 h3
