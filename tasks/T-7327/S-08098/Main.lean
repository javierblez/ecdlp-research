import Mathlib

/-!
# T-7327: MOV-Pairing.1

For a supersingular curve `E : y^2 = x^3 + x` over `F_p` with `p == 3 mod 4`,
the rational group order is `p + 1`, which divides `p^2 - 1`; hence the
embedding degree is at most 2.  `ECDLP.R322.H1` proves the divisibility
`(p + 1) | (p^2 - 1)` with no `sorry` or custom axiom.
-/

namespace ECDLP
namespace R322

/-- `ECDLP.R322.H1` over natural numbers: `(p + 1) | (p^2 - 1)`. -/
theorem H1 (p : ℕ) : (p + 1) ∣ (p ^ 2 - 1) := by
  cases p with
  | zero => simp
  | succ n =>
      refine ⟨n, ?_⟩
      have hplus : (n + 2) * n + 1 = (n + 1) ^ 2 := by ring
      have hsq : (n + 1) ^ 2 - 1 = (n + 2) * n := by
        rw [← hplus, Nat.add_sub_cancel]
      simpa [Nat.succ_eq_add_one, add_assoc] using hsq

/-- Integer form of `ECDLP.R322.H1`: `(p + 1) | (p^2 - 1)` for all `p : ℤ`. -/
theorem H1_int (p : ℤ) : (p + 1) ∣ (p ^ 2 - 1) :=
  ⟨p - 1, by ring⟩

/-- Exact factorisation of `p^2 - 1`. -/
theorem sq_sub_one_eq (p : ℤ) : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring

end R322
end ECDLP
