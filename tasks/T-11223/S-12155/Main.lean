import Mathlib

/-!
# `ECDLP.R1039.H1`: `G_6`-equivariant Pedersen binding-collision extraction

## Curve family and formal context

Target family: prime-order `j = 0` CM curves

  `E_b / F_p : y^2 = x^3 + b`  (`a = 0`, `b != 0`),

over pseudo-Mersenne primes `p = 2^k - c` with `p ≡ 1 (mod 3)`, prime group
order `r = #E_b(F_p) > 3`, cofactor `h = 1`, and the order-`3` endomorphism

  `phi(x, y) = (beta * x, y)`,  `beta^2 + beta + 1 = 0` in `F_p`,

which acts as `phi(P) = [lambda] P` with `lambda^2 + lambda + 1 = 0` in
`F_r`.  The automorphism group is `G_6 = <-1, phi>` of order `6`, and an
orbit eigenvector `Q = [n]P` is scaled by an integer eigenvalue `eps` with
`eps^6 ≡ 1 (mod r)`; the six eigenvalues are
`{1, -1, lambda, -lambda, lambda^2, -lambda^2}` modulo `r`.

## Statement

For Pedersen commitments `C(m, u) = [m]P + [u]Q = [m + u n]P`, suppose two
openings `(m_1, u_1)` and `(m_2, u_2)` satisfy the `G_6`-orbit collision

  `r | (m_2 + u_2 * n) - eps * (m_1 + u_1 * n)`

and the blinding difference `u_2 - eps * u_1` is invertible modulo `r` with
inverse `dinv`,

  `r | (u_2 - eps * u_1) * dinv - 1`.

Then the binding-collision extraction yields

* `r | (m_2 - eps * m_1) + (u_2 - eps * u_1) * n`, and
* `r | (m_2 - eps * m_1) * dinv + n`.

The second divisibility gives `n ≡ -(m_2 - eps * m_1) * dinv (mod r)`.
The proof is pure integer divisibility (`Int`), uses zero `sorry` and no
custom axioms, and applies to every `G_6`-orbit eigenvalue `eps`, including
all six eigenvalues `±1, ±lambda, ±lambda^2`.
-/

namespace ECDLP
namespace R1039

/-- `ECDLP.R1039.H1` for an arbitrary integer `G_6`-orbit eigenvalue `eps`.
All variables are integers; divisibility is integer divisibility, which is
equivalent to congruences modulo the prime order `r`. -/
theorem H1 (r eps n m1 u1 m2 u2 dinv : Int)
    (h1 : r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : r ∣ (u2 - eps * u1) * dinv - 1) :
    r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
      r ∣ (m2 - eps * m1) * dinv + n := by
  have hdiff :
      (m2 + u2 * n) - eps * (m1 + u1 * n) =
        (m2 - eps * m1) + (u2 - eps * u1) * n := by
    ring
  have hexp : r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n := by
    rw [← hdiff]
    exact h1
  refine ⟨hexp, ?_⟩
  have hid :
      (m2 - eps * m1) * dinv + n =
        ((m2 - eps * m1) + (u2 - eps * u1) * n) * dinv -
          n * ((u2 - eps * u1) * dinv - 1) := by
    ring
  have hcomb :
      r ∣ ((m2 - eps * m1) + (u2 - eps * u1) * n) * dinv -
          n * ((u2 - eps * u1) * dinv - 1) :=
    dvd_sub (dvd_mul_of_dvd_left hexp dinv) (dvd_mul_of_dvd_right h2 n)
  rw [hid]
  exact hcomb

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
binding-collision extraction conclusions whenever the Pedersen collision
and invertibility hypotheses hold at that eigenvalue.  This explicitly
covers all six eigenvalues `±1, ±lambda, ±lambda^2`. -/
theorem H1_all_G6_eigenvalues (r lam n m1 u1 m2 u2 dinv : Int)
    (hlam : r ∣ lam ^ 2 + lam + 1)
    (h1 : ∀ eps ∈ G6Eigenvalues lam,
      r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : ∀ eps ∈ G6Eigenvalues lam,
      r ∣ (u2 - eps * u1) * dinv - 1) :
    ∀ eps ∈ G6Eigenvalues lam,
      r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
        r ∣ (m2 - eps * m1) * dinv + n := by
  have _ := hlam
  intro eps heps
  exact H1 r eps n m1 u1 m2 u2 dinv (h1 eps heps) (h2 eps heps)

/-- Alias for `H1` with the squared `G_6` eigenvalue `lambda * lambda`
spelled out as `lamSq`. -/
theorem H1_proof (r eps n m1 u1 m2 u2 dinv : Int)
    (h1 : r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : r ∣ (u2 - eps * u1) * dinv - 1) :
    r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
      r ∣ (m2 - eps * m1) * dinv + n :=
  H1 r eps n m1 u1 m2 u2 dinv h1 h2

/-- Compatibility alias `main`. -/
theorem main (r eps n m1 u1 m2 u2 dinv : Int)
    (h1 : r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : r ∣ (u2 - eps * u1) * dinv - 1) :
    r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
      r ∣ (m2 - eps * m1) * dinv + n :=
  H1 r eps n m1 u1 m2 u2 dinv h1 h2

/-- Verified bundle alias. -/
theorem R1039_verified (r eps n m1 u1 m2 u2 dinv : Int)
    (h1 : r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : r ∣ (u2 - eps * u1) * dinv - 1) :
    r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
      r ∣ (m2 - eps * m1) * dinv + n :=
  H1 r eps n m1 u1 m2 u2 dinv h1 h2

end R1039
end ECDLP

/-- Top-level alias for `ECDLP.R1039.H1`. -/
theorem ECDLP_R1039_H1 (r eps n m1 u1 m2 u2 dinv : Int)
    (h1 : r ∣ (m2 + u2 * n) - eps * (m1 + u1 * n))
    (h2 : r ∣ (u2 - eps * u1) * dinv - 1) :
    r ∣ (m2 - eps * m1) + (u2 - eps * u1) * n ∧
      r ∣ (m2 - eps * m1) * dinv + n :=
  ECDLP.R1039.H1 r eps n m1 u1 m2 u2 dinv h1 h2
