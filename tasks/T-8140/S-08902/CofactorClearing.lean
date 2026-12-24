import Mathlib.Tactic

/-!
# T-8140 companion: cofactor-clearing `h`-torsion annihilation and prime-subgroup bijectivity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R353`
proving `ECDLP.R353.H3`: whenever `u * h + v * r = 1` (`gcd(h, r) = 1`),
cofactor multiplication `x ↦ h * x` annihilates `h`-torsion (`h | h * x`),
is invertible modulo `r` (`r | (u * (h * x) - x)`), and is injective on
`ℤ / rℤ` (`r | (h * k1 - h * k2) ↔ r | (k1 - k2)`).
-/

namespace ECDLP.R353

/-- **T-8140 target theorem `ECDLP.R353.H3`**: cofactor-clearing identities and
prime-subgroup injectivity. -/
theorem H3 (u v h r x k1 k2 : ℤ) (hbez : u * h + v * r = 1) :
    h ∣ (h * x) ∧
    r ∣ (u * (h * x) - x) ∧
    (r ∣ (h * k1 - h * k2) ↔ r ∣ (k1 - k2)) := by
  refine ⟨⟨x, by ring⟩, ⟨-v * x, by linear_combination x * hbez⟩, ?_⟩
  constructor
  · intro hd
    rcases hd with ⟨q, hq⟩
    refine ⟨u * q + v * (k1 - k2), ?_⟩
    linear_combination u * hq - (k1 - k2) * hbez
  · intro hd
    rcases hd with ⟨q, hq⟩
    refine ⟨h * q, ?_⟩
    linear_combination h * hq

end ECDLP.R353
