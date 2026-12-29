import Mathlib

/-- `e n` is 1 when 3 divides n and 0 otherwise. -/
def e (n : ℕ) : ℕ := if 3 ∣ n then 1 else 0

example : e 3 = 1 := by norm_num [e]
example : e 6 = 1 := by norm_num [e]
example : e 9 = 1 := by norm_num [e]
example : e 5 = 0 := by norm_num [e]
example : e 7 = 0 := by norm_num [e]
example : e 8 = 0 := by norm_num [e]

/-- A finite exponent support is 3-sparse in residue `r` when every exponent is `r` mod 3. -/
def SparseExps (s : Finset ℕ) (r : ℕ) : Prop :=
  ∀ i ∈ s, i % 3 = r % 3

/-- The union of two sparse supports with the same residue is sparse. -/
lemma sparse_union {s t : Finset ℕ} {r₁ r₂ : ℕ}
    (hs : SparseExps s r₁) (ht : SparseExps t r₂) (h : r₁ % 3 = r₂ % 3) :
    SparseExps (s ∪ t) r₁ := by
  intro i hi
  simp only [Finset.mem_union] at hi
  rcases hi with hi | hi
  · exact hs i hi
  · have hi2 := ht i hi
    rw [← h] at hi2
    exact hi2