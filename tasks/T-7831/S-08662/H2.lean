import Mathlib

/-!
# T-7831 (ECDLP.R985.H2): Vandermonde MITM optimality and binary-subset facts

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax):

1. `vandermonde_mitm_optimality`: `(Nat.choose m t)^2 ≤ Nat.choose (2*m) (2*t)`;
2. `bitVal_injective`: for `S : Finset (Fin n)`, the binary value
   `bitVal S = ∑ i ∈ S, 2 ^ i` is injective, and `bitVal S < 2^n`;
3. `card_weight_eq_choose`: exactly `Nat.choose n k` subsets of `Fin n` have
   cardinality `k`.
-/

namespace ECDLP.R985

/-- Binary-subset value `∑_{i ∈ S} 2^i` for a subset of `Fin n`. -/
def bitVal {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i : ℕ)

/-- `bitVal` as a geometric sum over the image of `S` under `Fin.val`. -/
lemma bitVal_eq_sum_image {n : ℕ} (S : Finset (Fin n)) :
    bitVal S = ∑ k ∈ S.image Fin.val, 2 ^ k := by
  dsimp only [bitVal]
  rw [Finset.sum_image]
  intro a _ b _ h
  exact Fin.ext h

/-- Distinct bit-subsets represent distinct scalars (binary expansion uniqueness). -/
theorem bitVal_injective (n : ℕ) : Function.Injective (bitVal (n := n)) := by
  intro S1 S2 h
  have himg : S1.image Fin.val = S2.image Fin.val := by
    apply Finset.geomSum_injective (by norm_num : 2 ≤ 2)
    simpa [bitVal_eq_sum_image] using h
  ext i
  constructor
  · intro hi
    have hmem : (i : ℕ) ∈ S1.image Fin.val :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [himg] at hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have h_eq : j = i := Fin.ext hji
    simpa [h_eq] using hj
  · intro hi
    have hmem : (i : ℕ) ∈ S2.image Fin.val :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [← himg] at hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    have h_eq : j = i := Fin.ext hji
    simpa [h_eq] using hj

/-- The exact implication form required for binary-subset injectivity. -/
theorem bitVal_eq_imp_eq {n : ℕ} {S1 S2 : Finset (Fin n)}
    (h : bitVal S1 = bitVal S2) : S1 = S2 :=
  bitVal_injective n h

/-- Every subset of `Fin n` represents a scalar strictly below `2^n`. -/
theorem bitVal_lt_two_pow {n : ℕ} (S : Finset (Fin n)) : bitVal S < 2 ^ n := by
  rw [bitVal_eq_sum_image]
  apply Nat.geomSum_lt (by norm_num : 2 ≤ 2)
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact i.isLt

/-- Vandermonde square-root MITM optimality:
`(Nat.choose m t)^2 ≤ Nat.choose (2*m) (2*t)` for all `m t : ℕ`. -/
theorem vandermonde_mitm_optimality (m t : ℕ) :
    (Nat.choose m t) ^ 2 ≤ Nat.choose (2 * m) (2 * t) := by
  have h := Nat.add_choose_eq m m (2 * t)
  rw [show m + m = 2 * m by omega] at h
  rw [h]
  have hmem : ((t, t) : ℕ × ℕ) ∈
      Finset.HasAntidiagonal.antidiagonal (2 * t) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  calc
    (Nat.choose m t) ^ 2 = Nat.choose m t * Nat.choose m t := by ring
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (2 * t),
          Nat.choose m ij.1 * Nat.choose m ij.2 := by
        simpa using Finset.single_le_sum
          (f := fun ij : ℕ × ℕ => Nat.choose m ij.1 * Nat.choose m ij.2)
          (fun _ _ => Nat.zero_le _) hmem

/-- Exact `k`-weight subset cardinality:
there are exactly `Nat.choose n k` subsets of `Fin n` with cardinality `k`. -/
theorem card_weight_eq_choose (n k : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card =
      Nat.choose n k := by
  rw [Finset.univ_filter_card_eq (α := Fin n) k]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bundled `ECDLP.R985.H2` theorem. -/
theorem H2 :
    (∀ m t : ℕ, (Nat.choose m t) ^ 2 ≤ Nat.choose (2 * m) (2 * t)) ∧
    (∀ n : ℕ, Function.Injective (bitVal (n := n))) ∧
    (∀ n k : ℕ,
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card =
        Nat.choose n k) :=
  ⟨vandermonde_mitm_optimality, bitVal_injective, card_weight_eq_choose⟩

end ECDLP.R985
