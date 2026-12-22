import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B88G_1

def polyEval {F : Type*} [CommRing F] (n : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ j ∈ Finset.range n, c j * x ^ j

def deepQuot {F : Type*} [CommRing F] (n : ℕ) (c : ℕ → F) (z x : F) : F :=
  ∑ j ∈ Finset.range n, c j * ∑ k ∈ Finset.range j, x ^ k * z ^ (j - 1 - k)

/-- `DEEP-FRI` / `ethSTARK` Out-of-Domain Quotient Shifting, `DEEP-ALI` Batched Composition &
    2-Point AIR Transition Consistency Theorem (Ben-Sasson-Goldberg-Kopparty-Saraf, 2019). -/
theorem deep_fri_ood_quotient_and_deep_ali
    {F : Type*} [CommRing F] :
    (∀ (n : ℕ) (c : ℕ → F) (z x : F),
      polyEval n c x - polyEval n c z = (x - z) * deepQuot n c z x) ∧
    (∀ (m n : ℕ) (c : ℕ → ℕ → F) (z inv α : ℕ → F) (x : F),
      (∀ i, i < m → (x - z i) * inv i = 1) →
      (∑ i ∈ Finset.range m, α i * (polyEval n (c i) x - polyEval n (c i) (z i)) * inv i) =
      ∑ i ∈ Finset.range m, α i * deepQuot n (c i) (z i) x) ∧
    (∀ (n : ℕ) (c : ℕ → F) (z1 z2 β1 β2 x : F),
      (x - z1) * (x - z2) * (β1 * deepQuot n c z1 x + β2 * deepQuot n c z2 x) =
      β1 * (polyEval n c x - polyEval n c z1) * (x - z2) +
      β2 * (polyEval n c x - polyEval n c z2) * (x - z1)) := by
  have hpow_diff : ∀ (j : ℕ) (x z : F),
      x ^ j - z ^ j = (x - z) * ∑ k ∈ Finset.range j, x ^ k * z ^ (j - 1 - k) := by
    intro j x z
    induction j with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hshift : (∑ k ∈ Finset.range d, x ^ k * z ^ (d - k)) =
          z * ∑ k ∈ Finset.range d, x ^ k * z ^ (d - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < d := Finset.mem_range.mp hk
        have hexp : d - k = (d - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hd0 : d - d = 0 := Nat.sub_self d
      have hsub1 : d + 1 - 1 = d := by omega
      simp only [hsub1]
      rw [hshift, hd0, pow_zero, mul_one]
      calc x ^ (d + 1) - z ^ (d + 1)
          = z * (x ^ d - z ^ d) + (x - z) * x ^ d := by rw [pow_succ, pow_succ]; ring
        _ = z * ((x - z) * ∑ k ∈ Finset.range d, x ^ k * z ^ (d - 1 - k)) + (x - z) * x ^ d := by rw [ih]
        _ = (x - z) * (z * (∑ k ∈ Finset.range d, x ^ k * z ^ (d - 1 - k)) + x ^ d) := by ring
  have hood : ∀ (n : ℕ) (c : ℕ → F) (z x : F),
      polyEval n c x - polyEval n c z = (x - z) * deepQuot n c z x := by
    intro n c z x
    unfold polyEval deepQuot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc c j * x ^ j - c j * z ^ j = c j * (x ^ j - z ^ j) := by ring
      _ = c j * ((x - z) * ∑ k ∈ Finset.range j, x ^ k * z ^ (j - 1 - k)) := by rw [hpow_diff]
      _ = (x - z) * (c j * ∑ k ∈ Finset.range j, x ^ k * z ^ (j - 1 - k)) := by ring
  refine ⟨hood, ?_, ?_⟩
  · intro m n c z inv α x hinv
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hood n (c i) (z i) x]
    calc α i * ((x - z i) * deepQuot n (c i) (z i) x) * inv i
        = α i * ((x - z i) * inv i) * deepQuot n (c i) (z i) x := by ring
      _ = α i * 1 * deepQuot n (c i) (z i) x := by rw [hinv i (Finset.mem_range.mp hi)]
      _ = α i * deepQuot n (c i) (z i) x := by ring
  · intro n c z1 z2 β1 β2 x
    rw [hood n c z1 x, hood n c z2 x]
    ring

end B88G_1
