import Mathlib.Tactic

/-!
# R1150 Step 1: OMDL Blinded-Challenge Algebraic Recovery Modulo `r`
(`ECDLP.R1150.H1`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r` and target `Q = [n]P`.

In the One-More Discrete Logarithm (OMDL) reduction, a challenge is blinded
to `Q' = [α]Q + [β]P = [n']P` with `n' ≡ α n + β (mod r)`.  If an oracle
returns `n_hat'` with `n_hat' ≡ n' (mod r)` and `α` has inverse
`α_inv` (`α α_inv ≡ 1 (mod r)`), `H1` recovers both
`n_hat' − β ≡ α n (mod r)` and `n ≡ (n_hat' − β) α_inv (mod r)`.

The theorem is pure integer divisibility and applies to every prime-order
subgroup of every admissible curve.  Evidence status: **proved** algebraic
reduction step (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1150

/-- `ECDLP.R1150.H1`: OMDL blinded-challenge algebraic recovery modulo
`r`. -/
theorem H1 (r n n' n_hat' alpha beta alpha_inv : Int)
    (hblind : r ∣ n' - (alpha * n + beta))
    (horacle : r ∣ n_hat' - n')
    (hinv : r ∣ alpha * alpha_inv - 1) :
    r ∣ (n_hat' - beta) - alpha * n ∧
      r ∣ (n_hat' - beta) * alpha_inv - n := by
  have hA : r ∣ (n_hat' - beta) - alpha * n := by
    have hid : (n_hat' - beta) - alpha * n =
        (n_hat' - n') + (n' - (alpha * n + beta)) := by ring
    rw [hid]
    exact dvd_add horacle hblind
  refine ⟨hA, ?_⟩
  have hA_mul : r ∣ ((n_hat' - beta) - alpha * n) * alpha_inv :=
    dvd_mul_of_dvd_left hA alpha_inv
  have hinv_mul : r ∣ (alpha * alpha_inv - 1) * n :=
    dvd_mul_of_dvd_left hinv n
  have hid2 : (n_hat' - beta) * alpha_inv - n =
      ((n_hat' - beta) - alpha * n) * alpha_inv +
        (alpha * alpha_inv - 1) * n := by ring
  rw [hid2]
  exact dvd_add hA_mul hinv_mul

/-- Alias `main` for `ECDLP.R1150.H1`. -/
theorem main (r n n' n_hat' alpha beta alpha_inv : Int)
    (hblind : r ∣ n' - (alpha * n + beta))
    (horacle : r ∣ n_hat' - n')
    (hinv : r ∣ alpha * alpha_inv - 1) :
    r ∣ (n_hat' - beta) - alpha * n ∧
      r ∣ (n_hat' - beta) * alpha_inv - n :=
  H1 r n n' n_hat' alpha beta alpha_inv hblind horacle hinv

end R1150
end ECDLP
