import Mathlib.Tactic

/-!
# R1144 Step 1: Schnorr special-soundness extraction modulo `r`
(`ECDLP.R1144.H1`)

## Scope and assumptions

For an arbitrary prime-order subgroup `<P>` of prime order `r` in
`E(F_p) : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) with target `Q = [n] P`, consider two
accepting Schnorr transcripts with the same commitment nonce `k` and
challenges `c_1, c_2`:

  `r | (s_1 - (k + c_1 n))`,
  `r | (s_2 - (k + c_2 n))`,

together with invertibility of the challenge difference `c_2 - c_1`
modulo `r`:

  `r | ((c_2 - c_1) * Delta_inv - 1)`.

The proof is pure integer divisibility over `Int`, so it applies uniformly
to every admissible prime-order subgroup of every short-Weierstrass curve
over a prime field, and in fact to any modulus `r != 0`.

## Proved extraction

* `r | ((s_2 - s_1) - (c_2 - c_1) n)` (cancel the common nonce `k`);
* `r | ((s_2 - s_1) * Delta_inv - n)` (divide by the invertible challenge
  difference to recover the discrete-log witness `n mod r`).

Evidence label: **proved** algebraic reduction step (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1144

/-- Parameters of an admissible prime-order subgroup `<P>` of order `r`
on `E/F_p : y^2 = x^3 + a x + b`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1144.H1`: lossless Schnorr special-soundness discrete-log
extraction modulo `r`. -/
theorem H1 (r k n c1 s1 c2 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + c1 * n))
    (h2 : r ∣ s2 - (k + c2 * n))
    (h3 : r ∣ (c2 - c1) * dinv - 1) :
    r ∣ (s2 - s1) - (c2 - c1) * n ∧
      r ∣ (s2 - s1) * dinv - n := by
  have hdiff : r ∣ (s2 - s1) - (c2 - c1) * n := by
    have hlin :
        (s2 - (k + c2 * n)) - (s1 - (k + c1 * n)) =
          (s2 - s1) - (c2 - c1) * n := by
      ring
    have hd : r ∣ (s2 - (k + c2 * n)) - (s1 - (k + c1 * n)) :=
      dvd_sub h2 h1
    rwa [hlin] at hd
  refine ⟨hdiff, ?_⟩
  have hid :
      (s2 - s1) * dinv - n =
        ((s2 - s1) - (c2 - c1) * n) * dinv +
          n * ((c2 - c1) * dinv - 1) := by
    ring
  have hcomb :
      r ∣ ((s2 - s1) - (c2 - c1) * n) * dinv +
          n * ((c2 - c1) * dinv - 1) :=
    dvd_add (dvd_mul_of_dvd_left hdiff dinv) (dvd_mul_of_dvd_right h3 n)
  rwa [← hid] at hcomb

/-- Alias `main` for `ECDLP.R1144.H1`. -/
theorem main (r k n c1 s1 c2 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + c1 * n))
    (h2 : r ∣ s2 - (k + c2 * n))
    (h3 : r ∣ (c2 - c1) * dinv - 1) :
    r ∣ (s2 - s1) - (c2 - c1) * n ∧
      r ∣ (s2 - s1) * dinv - n :=
  H1 r k n c1 s1 c2 s2 dinv h1 h2 h3

/-- Recovered witness congruence form: `n ≡ (s2 - s1) * Dinv (mod r)`
is equivalent to the extraction divisibility `r | (s2 - s1) * Dinv - n`
when `(c2 - c1) Dinv ≡ 1 (mod r)`. -/
theorem extracted_witness_form (r k n c1 s1 c2 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + c1 * n))
    (h2 : r ∣ s2 - (k + c2 * n))
    (h3 : r ∣ (c2 - c1) * dinv - 1) :
    r ∣ n - (s2 - s1) * dinv := by
  have h := (H1 r k n c1 s1 c2 s2 dinv h1 h2 h3).2
  have heq : n - (s2 - s1) * dinv = -((s2 - s1) * dinv - n) := by ring
  rw [heq]
  exact dvd_neg.mpr h

end R1144
end ECDLP
