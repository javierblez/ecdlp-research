import Mathlib.Tactic

/-!
# R1041 Step 1: `G_6`-equivariant Okamoto witness-collision extraction
(`ECDLP.R1041.H1`)

Target family: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with `a = 0`, `b ∈ F_p^*`, prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, order-3 endomorphism
`φ(x,y) = (βx,y)` (`β^2 + β + 1 ≡ 0 mod p`, `φ(P) = [λ]P`,
`λ^2 + λ + 1 ≡ 0 mod r`), and automorphism group
`G_6 = ⟨-1, φ⟩`.

In two-generator Okamoto identification with public generators `P`,
`Q = [n]P`, and public key `Y = [x_1]P + [x_2]Q`, two accepting
transcripts whose commitments collide up to `ε ∈ G_6` satisfy

`r ∣ ((Δs1 + Δs2 n) - Δe (x1 + x2 n))`.

Given inverses `r ∣ (Δe Δinv - 1)` and
`r ∣ ((Δs2 Δinv - x2) δinv - 1)`, `H1` extracts both the witness relation
`r ∣ ((Δs1 Δinv - x1) + (Δs2 Δinv - x2) n)` and the secret scalar
`r ∣ ((Δs1 Δinv - x1) δinv + n)`.

The proof is pure integer divisibility and applies to every admissible
curve in the stated family.  Evidence status: **proved** algebraic
extraction (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1041

/-- `ECDLP.R1041.H1`: `G_6`-equivariant Okamoto witness-collision
extraction modulo `r`. -/
theorem H1 (r ds1 ds2 n de dinv x1 x2 delta_inv : Int)
    (hrel : r ∣ (ds1 + ds2 * n) - de * (x1 + x2 * n))
    (hde : r ∣ de * dinv - 1)
    (hdelta : r ∣ (ds2 * dinv - x2) * delta_inv - 1) :
    r ∣ (ds1 * dinv - x1) + (ds2 * dinv - x2) * n ∧
      r ∣ (ds1 * dinv - x1) * delta_inv + n := by
  have hA_rel : r ∣ (ds1 * dinv - x1) + (ds2 * dinv - x2) * n := by
    have hrel_mul : r ∣ ((ds1 + ds2 * n) - de * (x1 + x2 * n)) * dinv :=
      dvd_mul_of_dvd_left hrel dinv
    have hde_mul : r ∣ (de * dinv - 1) * (x1 + x2 * n) :=
      dvd_mul_of_dvd_left hde (x1 + x2 * n)
    have hid :
        (ds1 * dinv - x1) + (ds2 * dinv - x2) * n =
          ((ds1 + ds2 * n) - de * (x1 + x2 * n)) * dinv +
            (de * dinv - 1) * (x1 + x2 * n) := by
      ring
    rw [hid]
    exact dvd_add hrel_mul hde_mul
  refine ⟨hA_rel, ?_⟩
  have hA_mul : r ∣ ((ds1 * dinv - x1) +
      (ds2 * dinv - x2) * n) * delta_inv :=
    dvd_mul_of_dvd_left hA_rel delta_inv
  have hdelta_mul : r ∣ ((ds2 * dinv - x2) * delta_inv - 1) * n :=
    dvd_mul_of_dvd_left hdelta n
  have hsub := dvd_sub hA_mul hdelta_mul
  have hid2 :
      (ds1 * dinv - x1) * delta_inv + n =
        ((ds1 * dinv - x1) + (ds2 * dinv - x2) * n) * delta_inv -
          ((ds2 * dinv - x2) * delta_inv - 1) * n := by
    ring
  rwa [hid2]

/-- Alias `main` for `ECDLP.R1041.H1`. -/
theorem main (r ds1 ds2 n de dinv x1 x2 delta_inv : Int)
    (hrel : r ∣ (ds1 + ds2 * n) - de * (x1 + x2 * n))
    (hde : r ∣ de * dinv - 1)
    (hdelta : r ∣ (ds2 * dinv - x2) * delta_inv - 1) :
    r ∣ (ds1 * dinv - x1) + (ds2 * dinv - x2) * n ∧
      r ∣ (ds1 * dinv - x1) * delta_inv + n :=
  H1 r ds1 ds2 n de dinv x1 x2 delta_inv hrel hde hdelta

end R1041
end ECDLP
