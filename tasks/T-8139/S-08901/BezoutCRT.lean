import Mathlib.Tactic

/-!
# T-8139 companion: Bézout CRT secret-key recovery from small-subgroup ECDH residues

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R353`
proving `ECDLP.R353.H2`: whenever `u * m1 + v * m2 = 1`, `m1 | (k - r1)`, and
`m2 | (k - r2)`, the CRT lift `kstar = r1 * v * m2 + r2 * u * m1` satisfies
`m1 | (kstar - r1)`, `m2 | (kstar - r2)`, and `(m1 * m2) | (k - kstar)`.
-/

namespace ECDLP.R353

/-- **T-8139 target theorem `ECDLP.R353.H2`**: Bézout CRT lift correctness. -/
theorem H2 (u v m1 m2 k r1 r2 : ℤ)
    (hbez : u * m1 + v * m2 = 1)
    (h1 : m1 ∣ (k - r1))
    (h2 : m2 ∣ (k - r2)) :
    let kstar : ℤ := r1 * v * m2 + r2 * u * m1
    m1 ∣ (kstar - r1) ∧
    m2 ∣ (kstar - r2) ∧
    (m1 * m2) ∣ (k - kstar) := by
  intro kstar
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨u * (r2 - r1), ?_⟩
    dsimp only [kstar]
    linear_combination r1 * hbez
  · refine ⟨v * (r1 - r2), ?_⟩
    dsimp only [kstar]
    linear_combination r2 * hbez
  · refine ⟨q1 * v + u * q2, ?_⟩
    dsimp only [kstar]
    linear_combination v * m2 * hq1 + u * m1 * hq2 - k * hbez

end ECDLP.R353
