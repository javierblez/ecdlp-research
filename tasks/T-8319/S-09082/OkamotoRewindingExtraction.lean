import Mathlib.Tactic

/-!
# T-8319 companion: Okamoto special-soundness rewinding extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R365`
proving `ECDLP.R365.H2`: from two accepting Okamoto transcripts
`(c, s1, s2)` and `(c', s1', s2')` for the same commitment `T = [t]G` and
`(c - c') * inv ≡ 1 (mod r)`, the rewound representation
`x1* = (s1 - s1') * inv`, `x2* = (s2 - s2') * inv` satisfies
`r | ((x1* + alpha * x2*) - y)`, where `y = x1 + alpha * x2` is the scalar of
the public key `Y = [y]G` and `H = [alpha]G`.
-/

namespace ECDLP.R365

/-- **T-8319 target theorem `ECDLP.R365.H2`**: Okamoto special-soundness
rewinding extraction.  The acceptance equations
`r | ((s1 + alpha*s2) - (t + c*y))` and
`r | ((s1' + alpha*s2') - (t + c'*y))` plus the inverse condition
`r | ((c - c')*inv - 1)` yield a valid representation
`x1* = (s1 - s1')*inv`, `x2* = (s2 - s2')*inv` of `y`. -/
theorem H2 (r c c' s1 s2 s1' s2' t y alpha inv : ℤ)
    (h1 : r ∣ ((s1 + alpha * s2) - (t + c * y)))
    (h2 : r ∣ ((s1' + alpha * s2') - (t + c' * y)))
    (hinv : r ∣ ((c - c') * inv - 1)) :
    let x1star : ℤ := (s1 - s1') * inv
    let x2star : ℤ := (s2 - s2') * inv
    r ∣ ((x1star + alpha * x2star) - y) := by
  intro x1star x2star
  have hA : r ∣ ((s1 + alpha * s2) - (t + c * y)) -
      ((s1' + alpha * s2') - (t + c' * y)) :=
    dvd_sub h1 h2
  have hcomb : r ∣ (((s1 + alpha * s2) - (t + c * y)) -
        ((s1' + alpha * s2') - (t + c' * y))) * inv +
      ((c - c') * inv - 1) * y :=
    dvd_add (dvd_mul_of_dvd_left hA inv) (dvd_mul_of_dvd_left hinv y)
  have heq : (((s1 + alpha * s2) - (t + c * y)) -
        ((s1' + alpha * s2') - (t + c' * y))) * inv +
      ((c - c') * inv - 1) * y =
      ((x1star + alpha * x2star) - y) := by
    dsimp only [x1star, x2star]
    ring
  rwa [heq] at hcomb

/-- Congruence form: the extracted representation satisfies
`x1* + alpha*x2* ≡ y (mod r)`. -/
theorem H2_extracted_representation_modEq (r c c' s1 s2 s1' s2' t y alpha inv : ℤ)
    (h1 : r ∣ ((s1 + alpha * s2) - (t + c * y)))
    (h2 : r ∣ ((s1' + alpha * s2') - (t + c' * y)))
    (hinv : r ∣ ((c - c') * inv - 1)) :
    let x1star : ℤ := (s1 - s1') * inv
    let x2star : ℤ := (s2 - s2') * inv
    (x1star + alpha * x2star) ≡ y [ZMOD r] := by
  intro x1star x2star
  have h := H2 r c c' s1 s2 s1' s2' t y alpha inv h1 h2 hinv
  rw [Int.modEq_iff_dvd]
  simpa [neg_sub] using dvd_neg.mpr h

end ECDLP.R365
