import Mathlib.Tactic

/-!
# T-8374 companion: inductive (x+c) | (x^n - (-c)^n) and q-SDH forgery extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R369`
proving `ECDLP.R369.H2`: by induction on `n : ℕ`,
`(x + c) | (x^n - (-c)^n)`, and whenever `r | (s*(x+c)-1)`,
`f = q*(x+c) + gamma`, and `r | (gamma*ginv - 1)`, one has
`r | (s - ginv*(s*f - q))`.
-/

namespace ECDLP.R369

/-- **T-8374 target theorem `ECDLP.R369.H2`**: polynomial factor lemma and
q-SDH forgery extraction identity. -/
theorem H2 {R : Type*} [CommRing R] (x c : R) (n : ℕ)
    (r s q f gamma ginv : R)
    (h_s : r ∣ (s * (x + c) - 1))
    (h_f : f = q * (x + c) + gamma)
    (h_inv : r ∣ (gamma * ginv - 1)) :
    (x + c) ∣ (x ^ n - (-c) ^ n) ∧
    r ∣ (s - ginv * (s * f - q)) := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨x * w + (-c) ^ n, ?_⟩
      rw [pow_succ, pow_succ]
      linear_combination x * hw
  · rw [h_f] at *
    have hcomb : r ∣ (-s) * (gamma * ginv - 1) +
        (-(ginv * q)) * (s * (x + c) - 1) :=
      dvd_add (dvd_mul_of_dvd_right h_inv (-s))
        (dvd_mul_of_dvd_right h_s (-(ginv * q)))
    have heq : (-s) * (gamma * ginv - 1) +
        (-(ginv * q)) * (s * (x + c) - 1) =
        s - ginv * (s * (q * (x + c) + gamma) - q) := by ring
    rwa [heq] at hcomb

/-- Inductive factor lemma isolated. -/
theorem factor_lemma {R : Type*} [CommRing R] (x c : R) (n : ℕ) :
    (x + c) ∣ (x ^ n - (-c) ^ n) :=
  (H2 x c n 1 0 0 0 0 0 (one_dvd _) (by ring) (one_dvd _)).1

end ECDLP.R369
