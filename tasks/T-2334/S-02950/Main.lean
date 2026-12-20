import Mathlib

/-! T-2334: finite non-adaptive preprocessing bound for generic-group ECDLP,
as exact finite counting statements (no asymptotics, no `o(sqrt r)` claim).

Model formalized here (the coverage core of the non-adaptive model):
* The challenge exponent is `x : ZMod r` (`r` prime order; primality is
  carried as a hypothesis where stated, although the counting bounds hold
  for every `r`).
* Preprocessing advice is a table of `S` stored entries `a : Fin S → ZMod r`.
  Its bit-length `B` satisfies `S ≤ B` (each stored entry costs at least
  one bit; this is the only encoding assumption used).
* The online phase makes `T` non-adaptive queries `q : Fin T → ZMod r`.
  Non-adaptivity is by typing: `q` is a function of the advice table only
  (see `NonAdaptiveStrategy`), with no challenge argument, so the query
  offsets are fixed before the challenge element is seen.
* Decoding succeeds on challenge `x` iff a stored/query collision covers
  it: `x = a i + q j` for some stored entry `i` and query `j` (the
  Hellman/BSGS collision form `Q - q_j·P = a_i·P` at exponent level).

Exact finite conclusions proved:
1. `#covered ≤ S * T` (success-count bound), hence success fraction
   `#covered / r ≤ S * T / r` in cross-multiplied Nat form.
2. Full coverage forces `r ≤ S * T`.
3. At `T * T ≤ r` (the finite form of `T ~ sqrt r`), full coverage forces
   `r ≤ S * S`, and with `S ≤ B`, `r ≤ B * B`: the advice bit-length is
   at least `sqrt r` in exact square form. Half coverage forces
   `r ≤ 4 * S * S`.
4. Contrast with the adaptive tradeoff: `S * T ≤ S * T * T` for `1 ≤ T`,
   so the non-adaptive coverage bound `r ≤ S * T` is strictly stronger
   than an `S * T^2`-shaped bound whenever `2 ≤ T` and `0 < S`.
5. Advice-string counting: there are exactly `2 ^ S` advice strings of
   `S` bits, and if each advice string covers at most `T` challenges then
   the union over all advice strings covers at most `2 ^ S * T`
   challenges.

Scope: this is the finite coverage/counting core. It does not formalize
the permutation-entropy (Shearer) argument of Dinur–Keller–Marmor 2025 for
fully general generic-group algorithms whose decoder may use arbitrary
label relations; within the stated collision-coverage model the constants
above are exact. -/

namespace T2334

/-- A non-adaptive preprocessing strategy: `S` stored advice entries and
`T` online query offsets. The query plan is a function of the advice
table only; by typing it cannot depend on the challenge element. -/
structure NonAdaptiveStrategy (r S T : ℕ) [NeZero r] where
  advice : Fin S → ZMod r
  queries : (Fin S → ZMod r) → Fin T → ZMod r

/-- The set of challenges covered by a strategy, as a `Finset`:
`x` is covered iff `x = a i + q j` for some stored entry `i` and
non-adaptive query `j`. -/
def covered {r S T : ℕ} [NeZero r] (strat : NonAdaptiveStrategy r S T) :
    Finset (ZMod r) :=
  Finset.univ.filter (fun x =>
    ∃ i : Fin S, ∃ j : Fin T, x = strat.advice i + strat.queries strat.advice j)

/-- Success-count bound: at most `S * T` challenges are covered.
The covered set is contained in the image of the `S * T` pairs `(i, j)`
under `(i, j) ↦ a i + q j`. -/
theorem covered_card_le {r S T : ℕ} [NeZero r] (strat : NonAdaptiveStrategy r S T) :
    (covered strat).card ≤ S * T := by
  have hsub : covered strat ⊆
      (Finset.univ ×ˢ Finset.univ).image
        (fun p : Fin S × Fin T =>
          strat.advice p.1 + strat.queries strat.advice p.2) := by
    intro x hx
    simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j, rfl⟩ := hx
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩
  calc (covered strat).card
      ≤ ((Finset.univ ×ˢ Finset.univ).image
          (fun p : Fin S × Fin T =>
            strat.advice p.1 + strat.queries strat.advice p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin S × Fin T)).card :=
        Finset.card_image_le
    _ = S * T := by simp [Finset.card_product]

/-- Success-fraction bound in cross-multiplied form: if `k` challenges
are covered then `k ≤ S * T`, so the covered fraction of the `r`
challenges is at most `S * T / r`. -/
theorem success_fraction_le {r S T k : ℕ} [NeZero r]
    (strat : NonAdaptiveStrategy r S T) (hk : k = (covered strat).card) :
    k ≤ S * T := by
  rw [hk]; exact covered_card_le strat

/-- Full coverage forces `r ≤ S * T`. Primality of `r` is the generic-group
setting; the counting bound itself needs only `0 < r` for the card of
`ZMod r` to be `r`. -/
theorem full_coverage_bound {r S T : ℕ} [NeZero r] (hr : Nat.Prime r)
    (strat : NonAdaptiveStrategy r S T)
    (hfull : ∀ x : ZMod r, ∃ i : Fin S, ∃ j : Fin T,
      x = strat.advice i + strat.queries strat.advice j) :
    r ≤ S * T := by
  have hcov : covered strat = Finset.univ := by
    ext x
    simp [covered, hfull x]
  have h1 := covered_card_le strat
  rw [hcov] at h1
  have h2 : (Finset.univ : Finset (ZMod r)).card = r := by
    rw [Finset.card_univ, ZMod.card r]
  omega

/-- Square-form corollary: `r ≤ S * T` with `T * T ≤ r` and `0 < r`
forces `r ≤ S * S`. This is the exact finite form of
"`T ~ sqrt r` requires `S ≥ sqrt r`". -/
theorem sqrt_corollary {r S T : ℕ} (hr : 0 < r)
    (hST : r ≤ S * T) (hT : T * T ≤ r) :
    r ≤ S * S := by
  have h1 : r * r ≤ (S * T) * (S * T) := Nat.mul_le_mul hST hST
  have h2 : (S * T) * (S * T) = (S * S) * (T * T) := by ring
  have h3 : (S * S) * (T * T) ≤ (S * S) * r :=
    Nat.mul_le_mul_left (S * S) hT
  have h4 : r * r ≤ (S * S) * r := by omega
  have h5 : r * r = r * r := rfl
  -- cancel the positive factor `r` on the right
  have h6 : r * r ≤ r * (S * S) := by
    have : (S * S) * r = r * (S * S) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h6 hr

/-- Bit-length form: if the advice encoding has bit-length `B ≥ S`
(each of the `S` stored entries costs at least one bit), full coverage
at `T * T ≤ r` forces `r ≤ B * B`, i.e. `B ≥ sqrt r` in square form. -/
theorem bit_length_corollary {r S T B : ℕ} [NeZero r] (hr : Nat.Prime r)
    (strat : NonAdaptiveStrategy r S T)
    (hfull : ∀ x : ZMod r, ∃ i : Fin S, ∃ j : Fin T,
      x = strat.advice i + strat.queries strat.advice j)
    (hT : T * T ≤ r) (hB : S ≤ B) :
    r ≤ B * B := by
  have h1 : r ≤ S * S :=
    sqrt_corollary hr.pos (full_coverage_bound hr strat hfull) hT
  have h2 : S * S ≤ B * B := Nat.mul_le_mul hB hB
  omega

/-- Half-coverage form: covering at least half the challenges
(`r ≤ 2 * #covered`) at `T * T ≤ r` forces `r ≤ 4 * S * S`. -/
theorem half_coverage_corollary {r S T : ℕ} [NeZero r] (hr : 0 < r)
    (strat : NonAdaptiveStrategy r S T)
    (hhalf : r ≤ 2 * (covered strat).card) (hT : T * T ≤ r) :
    r ≤ 4 * S * S := by
  have hST : r ≤ 2 * (S * T) := by
    have := covered_card_le strat
    omega
  have h1 : r * r ≤ (2 * (S * T)) * (2 * (S * T)) :=
    Nat.mul_le_mul hST hST
  have h2 : (2 * (S * T)) * (2 * (S * T)) = (4 * S * S) * (T * T) := by ring
  have h3 : (4 * S * S) * (T * T) ≤ (4 * S * S) * r :=
    Nat.mul_le_mul_left (4 * S * S) hT
  have h4 : r * r ≤ r * (4 * S * S) := by
    have heq : (4 * S * S) * r = r * (4 * S * S) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h4 hr

/-- Contrast with the adaptive `S * T^2` tradeoff shape: the non-adaptive
coverage bound `r ≤ S * T` implies the weaker `r ≤ S * T * T`, and the
gap is strict when `2 ≤ T` and `0 < S`. -/
theorem nonadaptive_stronger_than_adaptive_shape {r S T : ℕ}
    (hST : r ≤ S * T) (hT : 1 ≤ T) :
    r ≤ S * T * T := by
  have h1 : S * T ≤ S * T * T := by
    calc S * T = (S * T) * 1 := by ring
      _ ≤ (S * T) * T := Nat.mul_le_mul_left (S * T) hT
      _ = S * T * T := by ring
  omega

theorem adaptive_gap_strict {S T : ℕ} (hS : 0 < S) (hT : 2 ≤ T) :
    S * T < S * T * T := by
  have hpos : 0 < S * T := Nat.mul_pos hS (by omega)
  nlinarith [hpos, Nat.mul_pos hpos (show 0 < T - 1 by omega)]

/-- There are exactly `2 ^ S` advice strings of `S` bits. -/
theorem advice_string_count (S : ℕ) :
    Fintype.card (Fin S → Bool) = 2 ^ S := by
  simp [Fintype.card_fun]

/-- Advice-string union bound: if every `S`-bit advice string covers at
most `T` challenges, the union over all `2 ^ S` advice strings covers at
most `2 ^ S * T` challenges. -/
theorem advice_union_bound {r S T : ℕ} [NeZero r]
    (C : (Fin S → Bool) → Finset (ZMod r))
    (hC : ∀ a, (C a).card ≤ T) :
    (Finset.univ.biUnion C).card ≤ 2 ^ S * T := by
  calc (Finset.univ.biUnion C).card
      ≤ ∑ a ∈ (Finset.univ : Finset (Fin S → Bool)), (C a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin S → Bool)), T :=
        Finset.sum_le_sum (fun a _ => hC a)
    _ = 2 ^ S * T := by
        rw [Finset.sum_const, Finset.card_univ, advice_string_count]
        simp [smul_eq_mul]

/-- Combined finite statement: full coverage by the union of all
`S`-bit advice strings, each covering at most `T` challenges, forces
`r ≤ 2 ^ S * T`. -/
theorem advice_union_full_coverage {r S T : ℕ} [NeZero r] (hr : Nat.Prime r)
    (C : (Fin S → Bool) → Finset (ZMod r))
    (hC : ∀ a, (C a).card ≤ T)
    (hfull : Finset.univ.biUnion C = Finset.univ) :
    r ≤ 2 ^ S * T := by
  have h1 := advice_union_bound C hC
  rw [hfull] at h1
  have h2 : (Finset.univ : Finset (ZMod r)).card = r := by
    rw [Finset.card_univ, ZMod.card r]
  omega

end T2334
