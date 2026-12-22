import Mathlib

namespace ECDLP.R322

/-- If `a*p + b*r = 1`, then for every natural number `m` there are
`A, B : Int` with `A * p^m + B * r = 1`.  This is the Bezout form of
coprimality preserved under taking powers of the first argument. -/
lemma bezoutPow (p r : Int) (h : IsCoprime p r) :
    forall m : Nat, exists A B : Int, A * p ^ m + B * r = 1 := by
  intro m
  induction m with
  | zero =>
      exact ⟨1, 0, by ring⟩
  | succ m ih =>
      obtain ⟨A, B, hAB⟩ := ih
      obtain ⟨a, b, hab⟩ := h
      refine ⟨A * a, A * b * p ^ m + B * a * p + B * b * r, ?_⟩
      have hmul : (A * p ^ m + B * r) * (a * p + b * r) = 1 := by
        rw [hAB, hab, one_mul]
      rw [pow_succ]
      have hexp : (A * p ^ m + B * r) * (a * p + b * r) =
          A * a * (p ^ m * p) +
            (A * b * p ^ m + B * a * p + B * b * r) * r := by
        ring
      rw [hexp] at hmul
      exact hmul

/-- H2: for every prime `p`, coprime prime `r`, and integer `x`, if the
`m`-th power of `p` divides `r * x`, then that power already divides `x`.
This is the arithmetic core of mod-`p^m` prime-to-`p` torsion vanishing. -/
theorem H2 : forall (p r x : Int) (m : Nat),
    IsCoprime p r -> (p ^ m) ∣ (r * x) -> (p ^ m) ∣ x := by
  intro p r x m hcop hdvd
  obtain ⟨A, B, hAB⟩ := bezoutPow p r hcop m
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨A * x + B * k, ?_⟩
  calc
    x = 1 * x := by ring
    _ = (A * p ^ m + B * r) * x := by rw [hAB]
    _ = A * p ^ m * x + B * (r * x) := by ring
    _ = A * p ^ m * x + B * (p ^ m * k) := by rw [hk]
    _ = p ^ m * (A * x + B * k) := by ring

end ECDLP.R322
