import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B58G_1

open Finset

def haloProd {F : Type*} [Field F] : ℕ → (ℕ → F) → F → F
  | 0, _, _ => 1
  | d + 1, u, X => haloProd d u X * (1 + u d * X ^ (2 ^ d))

def haloCoeff {F : Type*} [Field F] : (d : ℕ) → (ℕ → F) → ℕ → F
  | 0, _, k => if k = 0 then 1 else 0
  | d + 1, u, k =>
      if k < 2 ^ d then haloCoeff d u k
      else if k < 2 ^ (d + 1) then u d * haloCoeff d u (k - 2 ^ d)
      else 0

private theorem halo_succinct_eval {F : Type*} [Field F] (u : ℕ → F) (X : F) :
    ∀ d : ℕ, haloProd d u X = ∑ k ∈ range (2 ^ d), haloCoeff d u k * X ^ k := by
  intro d
  induction d with
  | zero =>
      simp [haloProd, haloCoeff]
  | succ d ih =>
      rw [haloProd, ih, mul_add, mul_one, sum_mul]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, sum_range_add]
      have hlo : ∑ k ∈ range (2 ^ d), haloCoeff (d + 1) u k * X ^ k =
          ∑ k ∈ range (2 ^ d), haloCoeff d u k * X ^ k := by
        refine sum_congr rfl fun k hk => ?_
        have hlt : k < 2 ^ d := mem_range.mp hk
        simp only [haloCoeff, if_pos hlt]
      have hhi : ∑ k ∈ range (2 ^ d), haloCoeff (d + 1) u (2 ^ d + k) * X ^ (2 ^ d + k) =
          ∑ k ∈ range (2 ^ d), (haloCoeff d u k * X ^ k) * (u d * X ^ (2 ^ d)) := by
        refine sum_congr rfl fun k hk => ?_
        have hlt : k < 2 ^ d := mem_range.mp hk
        have hge : ¬ (2 ^ d + k < 2 ^ d) := by omega
        have hlt2 : 2 ^ d + k < 2 ^ (d + 1) := by rw [hpow]; omega
        simp only [haloCoeff, if_neg hge, if_pos hlt2, Nat.add_sub_cancel_left]
        rw [pow_add]; ring
      rw [hlo, hhi]

/-- `Halo` / `BCMS20` Pairing-Free IPA Polynomial-Commitment Accumulation Scheme over ANY `Field F` and `Module F G`:
    Exact `O(d)` Succinct Challenge Polynomial Expansion, Accumulator Folding & 2-Challenge Extraction. -/
theorem halo_bcms20_ipa_accumulation
    {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (I : Finset ι) (G0 : ι → G) (b : ι → F)
    (f1 f2 : ι → F) (v1 v2 : F) :
    (∀ (d : ℕ) (u : ℕ → F) (X : F),
      haloProd d u X = ∑ k ∈ range (2 ^ d), haloCoeff d u k * X ^ k) ∧
    (∀ r : F,
      (∑ i ∈ I, (f1 i + r * f2 i) • G0 i = (∑ i ∈ I, f1 i • G0 i) + r • (∑ i ∈ I, f2 i • G0 i)) ∧
      (∑ i ∈ I, (f1 i + r * f2 i) * b i = (∑ i ∈ I, f1 i * b i) + r * (∑ i ∈ I, f2 i * b i))) ∧
    (∀ r1 r2 : F, r1 ≠ r2 →
      ∑ i ∈ I, (f1 i + r1 * f2 i) * b i = v1 + r1 * v2 →
      ∑ i ∈ I, (f1 i + r2 * f2 i) * b i = v1 + r2 * v2 →
      ∑ i ∈ I, f1 i * b i = v1 ∧ ∑ i ∈ I, f2 i * b i = v2) := by
  have hsmul : ∀ (s : Finset ι) (r : F) (h : ι → G), r • ∑ i ∈ s, h i = ∑ i ∈ s, r • h i := by
    intro s r h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, smul_add, ih]
  have hlin : ∀ r : F,
      ∑ i ∈ I, (f1 i + r * f2 i) * b i = (∑ i ∈ I, f1 i * b i) + r * (∑ i ∈ I, f2 i * b i) := by
    intro r
    have hpt : ∀ i, (f1 i + r * f2 i) * b i = f1 i * b i + r * (f2 i * b i) := fun i => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
  refine ⟨fun d u X => halo_succinct_eval u X d, ?_, ?_⟩
  · intro r
    refine ⟨?_, hlin r⟩
    rw [hsmul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul]
  · intro r1 r2 hne e1 e2
    rw [hlin r1] at e1; rw [hlin r2] at e2
    set S1 := ∑ i ∈ I, f1 i * b i
    set S2 := ∑ i ∈ I, f2 i * b i
    have h2 : (r1 - r2) * (S2 - v2) = 0 := by
      calc (r1 - r2) * (S2 - v2) = (S1 + r1 * S2 - (v1 + r1 * v2)) - (S1 + r2 * S2 - (v1 + r2 * v2)) := by ring
        _ = 0 := by rw [e1, e2, sub_self, sub_self, sub_self]
    have hS2 : S2 = v2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne))
    have hS1 : S1 = v1 := by
      calc S1 = (S1 + r1 * S2) - r1 * S2 := by ring
        _ = (v1 + r1 * v2) - r1 * v2 := by rw [e1, hS2]
        _ = v1 := by ring
    exact ⟨hS1, hS2⟩

end B58G_1
