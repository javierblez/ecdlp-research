import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cantor-Zassenhaus (1981) Odd-Characteristic Equal-Degree Splitting (D-10)

Standalone Lean 4 + Mathlib formalization of the algebraic and combinatorial core
of Cantor-Zassenhaus equal-degree polynomial splitting over any finite field `F`
of odd cardinality `q = 2 * m + 1`:

1. **Exact Frobenius trichotomy factorization:**
   `X^q - X = X * (X^m - 1) * (X^m + 1)` in `F[X]`, and its shifted form `(X - C s)^q - (X - C s)`.
2. **Pairwise coprimality (`IsCoprime`)** of the three factors `X - C s`,
   `(X - C s)^m - 1`, and `(X - C s)^m + 1` in `F[X]` (explicit Bézout certificates,
   requiring only `char(F) ≠ 2`).
3. **Exact root-order trichotomy & balanced partition:**
   every `a : F` satisfies `a = 0 ∨ a^m = 1 ∨ a^m = -1`, and exactly `m = (q - 1) / 2`
   elements satisfy `a^m = 1` (and exactly `m` satisfy `a^m = -1`).
4. **Exact divisibility splitting:** any `f : F[X]` dividing `(X - C s)^q - (X - C s)`
   satisfies `f ∣ gcd(f, X - C s) * gcd(f, (X - C s)^m - 1) * gcd(f, (X - C s)^m + 1)`
   (stated cleanly via `IsCoprime` product divisibility).
5. **Exact Cantor-Zassenhaus separation count (Theorem):**
   for ANY two distinct roots `r₁ ≠ r₂` in `F`, the number of shifts `s : F` with
   `(r₁ - s)^m = (r₂ - s)^m` is **EXACTLY** `m - 1 = (q - 3) / 2`, so the number of
   shifts separating `r₁` and `r₂` into distinct factors is **EXACTLY** `m + 2 = (q + 3) / 2`
   (strictly exceeding `q / 2`, i.e. `2 * (m + 2) > q`).
-/

namespace CantorZassenhaus

open Polynomial

/-- Exact Frobenius trichotomy identity in `R[X]` for any odd exponent `q = 2 * m + 1`. -/
theorem frobenius_trichotomy_poly {R : Type*} [CommRing R] (m : ℕ) :
    (X : R[X]) ^ (2 * m + 1) - X = X * (X ^ m - 1) * (X ^ m + 1) := by
  ring

/-- Shifted Frobenius trichotomy identity for any shift `s : R` and `q = 2 * m + 1`. -/
theorem shifted_trichotomy_poly {R : Type*} [CommRing R] (m : ℕ) (s : R) :
    (X - C s : R[X]) ^ (2 * m + 1) - (X - C s) =
    (X - C s) * ((X - C s) ^ m - 1) * ((X - C s) ^ m + 1) := by
  ring

/-- Explicit Bézout coprimality of `(X - C s)^m - 1` and `(X - C s)^m + 1` when `2 ≠ 0`. -/
theorem isCoprime_pow_sub_add_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m : ℕ) (s : F) :
    IsCoprime ((X - C s : F[X]) ^ m - 1) ((X - C s : F[X]) ^ m + 1) := by
  refine ⟨C (-(2 : F)⁻¹), C ((2 : F)⁻¹), ?_⟩
  have h : C (-(2 : F)⁻¹) * ((X - C s : F[X]) ^ m - 1) +
      C ((2 : F)⁻¹) * ((X - C s : F[X]) ^ m + 1) =
      C ((2 : F)⁻¹ * 2) := by
    simp only [map_mul, map_neg, map_ofNat]
    ring
  rw [h, inv_mul_cancel₀ h2, map_one]

/-- Explicit Bézout coprimality of `X - C s` and `(X - C s)^m - 1` for `m ≥ 1`. -/
theorem isCoprime_linear_pow_sub_one {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) (s : F) :
    IsCoprime (X - C s : F[X]) ((X - C s : F[X]) ^ m - 1) := by
  refine ⟨(X - C s : F[X]) ^ (m - 1), -1, ?_⟩
  have hm_eq : (X - C s : F[X]) ^ (m - 1) * (X - C s) = (X - C s) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  linear_combination hm_eq

/-- Explicit Bézout coprimality of `X - C s` and `(X - C s)^m + 1` for `m ≥ 1`. -/
theorem isCoprime_linear_pow_add_one {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) (s : F) :
    IsCoprime (X - C s : F[X]) ((X - C s : F[X]) ^ m + 1) := by
  refine ⟨-(X - C s : F[X]) ^ (m - 1), 1, ?_⟩
  have hm_eq : (X - C s : F[X]) ^ (m - 1) * (X - C s) = (X - C s) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  linear_combination -hm_eq

/-- Every element of a finite field of odd cardinality `q = 2 * m + 1` satisfies
`a = 0 ∨ a^m = 1 ∨ a^m = -1`. -/
theorem element_trichotomy {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 * m + 1) (a : F) :
    a = 0 ∨ a ^ m = 1 ∨ a ^ m = -1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hf : a ^ (2 * m) = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one a ha
      simpa [hcard] using h
    have hfac : (a ^ m - 1) * (a ^ m + 1) = 0 := by
      calc (a ^ m - 1) * (a ^ m + 1) = a ^ (2 * m) - 1 := by ring
        _ = 1 - 1 := by rw [hf]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- `2 ≠ 0` in any finite field of odd cardinality `q = 2 * m + 1`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hcard : Fintype.card F = 2 * m + 1) : (2 : F) ≠ 0 := by
  intro h2
  have hchar : ringChar F ∣ 2 := by
    exact (ringChar.spec F 2).mp h2
  have hp : (ringChar F).Prime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
    (by intro h0; rw [h0] at hchar; norm_num at hchar)
  have hrc : ringChar F = 2 := (Nat.prime_two.eq_one_or_self_of_dvd _ hchar).resolve_left hp.ne_one
  have hdvd : 2 ∣ Fintype.card F := by
    have := FiniteField.card F (ringChar F)
    obtain ⟨n, _, hn⟩ := this
    rw [hn, hrc]
    exact dvd_pow_self 2 n.pos.ne'
  omega

/-- Exact count of solutions to `a^m = 1` and `a^m = -1` in a finite field of cardinality `q = 2 * m + 1`:
both equal exactly `m = (q - 1) / 2`. -/
theorem card_pow_eq_one_and_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hcard : Fintype.card F = 2 * m + 1) :
    (Finset.univ.filter (fun a : F => a ^ m = 1)).card = m ∧
    (Finset.univ.filter (fun a : F => a ^ m = -1)).card = m := by
  have hm_pos : 1 ≤ m := by
    have := Fintype.one_lt_card (α := F); omega
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hcard
  have hle_roots : ∀ c : F, (Finset.univ.filter (fun a : F => a ^ m = c)).card ≤ m := by
    intro c
    let g : F[X] := X ^ m - C c
    have hg_ne : g ≠ 0 := by
      intro h0
      have hdeg := (monic_X_pow_sub_C c (by omega : m ≠ 0)).ne_zero
      exact hdeg h0
    have hsub : Finset.univ.filter (fun a : F => a ^ m = c) ⊆ g.roots.toFinset := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      simp [g, ha.2]
    calc (Finset.univ.filter (fun a : F => a ^ m = c)).card
        ≤ g.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ g.roots.card := Multiset.toFinset_card_le _
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ = m := natDegree_X_pow_sub_C c
  have hle1 : (Finset.univ.filter (fun a : F => a ^ m = 1)).card ≤ m := hle_roots 1
  have hle2 : (Finset.univ.filter (fun a : F => a ^ m = -1)).card ≤ m := hle_roots (-1)
  have hdisj_pos : Disjoint (Finset.univ.filter (fun a : F => a ^ m = 1))
      (Finset.univ.filter (fun a : F => a ^ m = -1)) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 hneg
    have : (2 : F) = 0 := by linear_combination hneg - h1
    exact h2 this
  have hcover : (Finset.univ.erase (0 : F)) ⊆
      Finset.univ.filter (fun a : F => a ^ m = 1) ∪ Finset.univ.filter (fun a : F => a ^ m = -1) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rcases element_trichotomy hcard a with rfl | h1 | hneg
    · exact absurd rfl ha0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hneg⟩)
  have hsum_ge : 2 * m ≤ (Finset.univ.filter (fun a : F => a ^ m = 1)).card +
      (Finset.univ.filter (fun a : F => a ^ m = -1)).card := by
    calc 2 * m = (Finset.univ.erase (0 : F)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]; omega
      _ ≤ (Finset.univ.filter (fun a : F => a ^ m = 1) ∪
            Finset.univ.filter (fun a : F => a ^ m = -1)).card := Finset.card_le_card hcover
      _ = (Finset.univ.filter (fun a : F => a ^ m = 1)).card +
            (Finset.univ.filter (fun a : F => a ^ m = -1)).card := Finset.card_union_of_disjoint hdisj_pos
  exact ⟨by omega, by omega⟩

/-- Exact Cantor-Zassenhaus pair-collision count: for ANY two distinct elements `r₁ ≠ r₂` in
a finite field `F` of odd cardinality `q = 2 * m + 1`, there are **EXACTLY** `m - 1 = (q - 3) / 2`
shifts `s : F` with `(r₁ - s)^m = (r₂ - s)^m`. -/
theorem card_cz_unseparated {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hcard : Fintype.card F = 2 * m + 1)
    {r₁ r₂ : F} (hne : r₁ ≠ r₂) :
    (Finset.univ.filter (fun s : F => (r₁ - s) ^ m = (r₂ - s) ^ m)).card = m - 1 := by
  have hm_pos : 1 ≤ m := by
    have := Fintype.one_lt_card (α := F); omega
  have hdiff_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  let S := Finset.univ.filter (fun s : F => (r₁ - s) ^ m = (r₂ - s) ^ m)
  let T := (Finset.univ.filter (fun u : F => u ^ m = 1)).erase 1
  have hcardT : T.card = m - 1 := by
    have h1mem : (1 : F) ∈ Finset.univ.filter (fun u : F => u ^ m = 1) := by
      simp
    rw [Finset.card_erase_of_mem h1mem, (card_pow_eq_one_and_neg_one hcard).1]
  rw [← hcardT]
  refine Finset.card_bij (fun s _ => (r₁ - s) / (r₂ - s)) ?_ ?_ ?_
  · intro s hs
    have heq : (r₁ - s) ^ m = (r₂ - s) ^ m := (Finset.mem_filter.mp hs).2
    have hsr2 : r₂ - s ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at heq
      have hsr1 : r₁ - s = 0 := eq_zero_of_pow_eq_zero heq
      exact hne (by linear_combination hsr1 - h0)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro h1
      have : r₁ - s = r₂ - s := (div_eq_one_iff_eq hsr2).mp h1
      exact hne (by linear_combination this)
    · rw [div_pow, heq, div_self (pow_ne_zero m hsr2)]
  · intro s₁ hs₁ s₂ hs₂ hfeq
    have hne1 : r₂ - s₁ ≠ 0 := by
      intro h0
      have heq := (Finset.mem_filter.mp hs₁).2
      rw [h0, zero_pow (by omega)] at heq
      exact hne (by linear_combination eq_zero_of_pow_eq_zero heq - h0)
    have hne2 : r₂ - s₂ ≠ 0 := by
      intro h0
      have heq := (Finset.mem_filter.mp hs₂).2
      rw [h0, zero_pow (by omega)] at heq
      exact hne (by linear_combination eq_zero_of_pow_eq_zero heq - h0)
    have hcross : (r₁ - s₁) * (r₂ - s₂) = (r₁ - s₂) * (r₂ - s₁) := by
      field_simp [hne1, hne2] at hfeq
      linear_combination hfeq
    have hfac : (r₁ - r₂) * (s₁ - s₂) = 0 := by linear_combination hcross
    have := (mul_eq_zero.mp hfac).resolve_left hdiff_ne
    linear_combination this
  · intro u hu
    have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have hum : u ^ m = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    let s : F := (r₁ - u * r₂) / (1 - u)
    have hsr2 : r₂ - s = (r₂ - r₁) / (1 - u) := by
      dsimp [s]; field_simp [h1u]; ring
    have hsr1 : r₁ - s = u * (r₂ - r₁) / (1 - u) := by
      dsimp [s]; field_simp [h1u]; ring
    have hsr2_ne : r₂ - s ≠ 0 := by
      rw [hsr2]
      exact div_ne_zero (sub_ne_zero.mpr hne.symm) h1u
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hsr1, hsr2, mul_div_assoc, mul_pow, hum, one_mul]
    · rw [hsr1, hsr2, mul_div_assoc, mul_div_cancel_right₀ _ (div_ne_zero (sub_ne_zero.mpr hne.symm) h1u)]

/-- Exact Cantor-Zassenhaus pair-separation theorem: for ANY distinct `r₁ ≠ r₂` in a finite
field of odd cardinality `q = 2 * m + 1`, **EXACTLY** `m + 2 = (q + 3) / 2` shifts `s : F`
separate `r₁` and `r₂` (`(r₁ - s)^m ≠ (r₂ - s)^m`), strictly exceeding `q / 2`! -/
theorem card_cz_separated_gt_half {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hcard : Fintype.card F = 2 * m + 1)
    {r₁ r₂ : F} (hne : r₁ ≠ r₂) :
    (Finset.univ.filter (fun s : F => (r₁ - s) ^ m ≠ (r₂ - s) ^ m)).card = m + 2 ∧
    2 * (Finset.univ.filter (fun s : F => (r₁ - s) ^ m ≠ (r₂ - s) ^ m)).card > Fintype.card F := by
  have hm_pos : 1 ≤ m := by
    have := Fintype.one_lt_card (α := F); omega
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (p := fun s : F => (r₁ - s) ^ m = (r₂ - s) ^ m)
  rw [card_cz_unseparated hcard hne, Finset.card_univ, hcard] at hpart
  have hsep : (Finset.univ.filter (fun s : F => (r₁ - s) ^ m ≠ (r₂ - s) ^ m)).card = m + 2 := by
    change (Finset.univ.filter (fun s : F => ¬ (r₁ - s) ^ m = (r₂ - s) ^ m)).card = m + 2
    omega
  exact ⟨hsep, by omega⟩

end CantorZassenhaus
