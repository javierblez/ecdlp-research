import Mathlib.Tactic.Ring

namespace B08G_1

/-- 2-element and 3-element Montgomery simultaneous batch inversion over any `CommRing R`. -/
theorem mont_batch_inv_2_3 {R : Type*} [CommRing R] (a b c inv2 inv3 : R)
    (h2 : inv2 * (a * b) = 1) (h3 : inv3 * (a * b * c) = 1) :
    ((inv2 * b) * a = 1 ∧ (inv2 * a) * b = 1) ∧
    ((inv3 * (b * c)) * a = 1 ∧ (inv3 * (a * c)) * b = 1 ∧ (inv3 * (a * b)) * c = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · calc (inv2 * b) * a = inv2 * (a * b) := by ring
      _ = 1 := h2
  · calc (inv2 * a) * b = inv2 * (a * b) := by ring
      _ = 1 := h2
  · calc (inv3 * (b * c)) * a = inv3 * (a * b * c) := by ring
      _ = 1 := h3
  · calc (inv3 * (a * c)) * b = inv3 * (a * b * c) := by ring
      _ = 1 := h3
  · calc (inv3 * (a * b)) * c = inv3 * (a * b * c) := by ring
      _ = 1 := h3

/-- Product-splitting lemma for arbitrary lists over any `CommRing R`: every member `x ∈ xs`
    divides `xs.prod` via an explicit product cofactor `c` (prefix * suffix). -/
theorem list_prod_cofactor {R : Type*} [CommRing R] :
    ∀ (xs : List R) (x : R), x ∈ xs → ∃ c : R, c * x = xs.prod
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · refine ⟨ys.prod, ?_⟩
      simp only [List.prod_cons]
      ring
    · obtain ⟨c, hc⟩ := list_prod_cofactor ys x hmem
      refine ⟨y * c, ?_⟩
      simp only [List.prod_cons]
      calc (y * c) * x = y * (c * x) := by ring
        _ = y * ys.prod := by rw [hc]

/-- General arbitrary-`n` Montgomery batch inversion theorem: a single inversion `invP` of
    `xs.prod` recovers the exact inverse `invP * c` of every element `x ∈ xs`. -/
theorem mont_batch_inv_list {R : Type*} [CommRing R] (xs : List R) (invP : R)
    (hinv : invP * xs.prod = 1) :
    ∀ x ∈ xs, ∃ c : R, (invP * c) * x = 1 := by
  intro x hx
  obtain ⟨c, hc⟩ := list_prod_cofactor xs x hx
  refine ⟨c, ?_⟩
  calc (invP * c) * x = invP * (c * x) := by ring
    _ = invP * xs.prod := by rw [hc]
    _ = 1 := hinv

end B08G_1
