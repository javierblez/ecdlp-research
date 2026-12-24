import Mathlib

/-!
# T-7873 (Shoup-GGM.1 / R988): Shoup's Generic Group Model Lower Bound (Single-Target & Multi-Target)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving Shoup's Generic Group Model (GGM)
query lower bound for prime order `r`:

1. **Linear-collision extraction (`ggm_collision_extract`, `ggm_collision_extract_group`)**:
   if `a₁ + b₁ * x = a₂ + b₂ * x` in `ZMod r` (`r` prime) with `b₁ ≠ b₂`, then
   `x = (a₂ - a₁) * (b₁ - b₂)⁻¹`.
2. **Collision root uniqueness (`ggm_linear_root_unique`, `ggm_pair_root_card_le_one`)**:
   each non-trivial pair `(a₁, b₁), (a₂, b₂)` (`b₁ ≠ b₂`) collides for at most one secret `x : ZMod r`.
3. **Concrete Finset Shoup collision counting (`ggmHitSet`, `ggm_hitSet_card_bound`)**:
   for any transcript `L : Fin q → ZMod r × ZMod r` of `q` linear queries,
   `2 * (ggmHitSet L).card ≤ q * (q - 1)`.
4. **Single-target barriers (`ggm_half_success_barrier`, `ggm_finset_half_success_barrier`,
   `ggm_sqrt_query_lower_bound`, `ggm_general_query_lower_bound`)**:
   - `2 * hits ≤ q * (q - 1) → q * (q - 1) < r → 2 * hits < r`;
   - achieving `2 * hits ≥ r` forces `r ≤ q * (q - 1) ≤ q ^ 2` (`Ω(√r)` queries);
   - achieving success probability `≥ 1 / c` (`c * hits ≥ r`) forces `2 * r ≤ c * q ^ 2`.
5. **Multi-target (`N`-target) GGM barriers (`ggm_multi_target_barrier`,
   `ggm_multi_target_finset_barrier`, `ggm_multi_target_sqrt_lower_bound`)**:
   - `2 * hits ≤ N * (q * (q - 1)) → N * (q * (q - 1)) < r → 2 * hits < r`;
   - concrete union bound `2 * (ggmMultiHitSet L).card ≤ N * (q * (q - 1))`;
   - achieving `2 * hits ≥ r` across `N` targets forces `r ≤ N * q ^ 2` (`Ω(√(r / N))` queries).
-/

namespace ShoupGGM

open Finset

section LinearCollision

/-- **GGM linear-collision extraction (`ggm_collision_extract`)**:
over `ZMod r` (`r` prime), if two linear forms `(a₁, b₁)` and `(a₂, b₂)` with `b₁ ≠ b₂`
collide at secret `x : ZMod r`, then `x = (a₂ - a₁) * (b₁ - b₂)⁻¹`. -/
theorem ggm_collision_extract {r : ℕ} [Fact r.Prime] {a₁ b₁ a₂ b₂ x : ZMod r}
    (hb : b₁ ≠ b₂) (hcoll : a₁ + b₁ * x = a₂ + b₂ * x) :
    x = (a₂ - a₁) * (b₁ - b₂)⁻¹ := by
  have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
  have hmul : (b₁ - b₂) * x = a₂ - a₁ := by linear_combination hcoll
  calc
    x = (b₁ - b₂)⁻¹ * ((b₁ - b₂) * x) := by rw [inv_mul_cancel_left₀ hsub]
    _ = (b₁ - b₂)⁻¹ * (a₂ - a₁) := by rw [hmul]
    _ = (a₂ - a₁) * (b₁ - b₂)⁻¹ := mul_comm _ _

/-- Group-level GGM collision extraction: in any `AddCommGroup G` with prime-order generator `P`
(`addOrderOf P = r`) and `Q = x • P`, if `a₁ • P + b₁ • Q = a₂ • P + b₂ • Q` with
`(b₁ : ZMod r) ≠ (b₂ : ZMod r)`, then `(x : ZMod r) = (a₂ - a₁) * (b₁ - b₂)⁻¹`. -/
theorem ggm_collision_extract_group {G : Type*} [AddCommGroup G] {P Q : G} {r : ℕ}
    [Fact r.Prime] (hr : addOrderOf P = r) {a₁ b₁ a₂ b₂ x : ℤ}
    (hQ : Q = x • P)
    (hb : (b₁ : ZMod r) ≠ (b₂ : ZMod r))
    (hcoll : a₁ • P + b₁ • Q = a₂ • P + b₂ • Q) :
    (x : ZMod r) = ((a₂ : ZMod r) - (a₁ : ZMod r)) * ((b₁ : ZMod r) - (b₂ : ZMod r))⁻¹ := by
  have hzero : ((a₁ + b₁ * x) - (a₂ + b₂ * x)) • P = 0 := by
    have h1 : (a₁ + b₁ * x) • P = (a₂ + b₂ * x) • P := by
      simpa [hQ, add_zsmul, mul_zsmul] using hcoll
    rw [sub_zsmul, h1, add_neg_cancel]
  have hdvd : (r : ℤ) ∣ (a₁ + b₁ * x) - (a₂ + b₂ * x) := by
    rw [← hr]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzero
  have hz : (((a₁ + b₁ * x) - (a₂ + b₂ * x) : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hdvd
  push_cast at hz
  have hlin : (a₁ : ZMod r) + (b₁ : ZMod r) * (x : ZMod r) =
      (a₂ : ZMod r) + (b₂ : ZMod r) * (x : ZMod r) := sub_eq_zero.mp hz
  exact ggm_collision_extract hb hlin

/-- **GGM linear collision root uniqueness (`ggm_linear_root_unique`)**:
for any two linear forms `(a₁, b₁)` and `(a₂, b₂)` in `ZMod r` (`r` prime) with `b₁ ≠ b₂`,
at most one secret `x : ZMod r` satisfies `a₁ + b₁ * x = a₂ + b₂ * x`. -/
theorem ggm_linear_root_unique {r : ℕ} [Fact r.Prime] {a₁ b₁ a₂ b₂ x₁ x₂ : ZMod r}
    (hb : b₁ ≠ b₂)
    (h₁ : a₁ + b₁ * x₁ = a₂ + b₂ * x₁)
    (h₂ : a₁ + b₁ * x₂ = a₂ + b₂ * x₂) :
    x₁ = x₂ := by
  rw [ggm_collision_extract hb h₁, ggm_collision_extract hb h₂]

/-- Finset cardinality version of root uniqueness: each non-trivial pair collides on at most 1 secret. -/
theorem ggm_pair_root_card_le_one {r : ℕ} [Fact r.Prime] (a₁ b₁ a₂ b₂ : ZMod r) (hb : b₁ ≠ b₂) :
    (Finset.univ.filter (fun x : ZMod r => a₁ + b₁ * x = a₂ + b₂ * x)).card ≤ 1 := by
  have hsub : Finset.univ.filter (fun x : ZMod r => a₁ + b₁ * x = a₂ + b₂ * x) ⊆
      {(a₂ - a₁) * (b₁ - b₂)⁻¹} := by
    intro x hx
    rw [Finset.mem_singleton]
    exact ggm_collision_extract hb (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans (by simp)

end LinearCollision

section ConcreteShoupCounting

/-- Ordered strict pairs `{(i, j) : Fin q × Fin q | i < j}`. -/
def strictPairs (q : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)

/-- Exact identity `2 * |strictPairs q| = q * (q - 1)`. -/
theorem two_mul_card_strictPairs (q : ℕ) :
    2 * (strictPairs q).card = q * (q - 1) := by
  let upper := Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)
  let lower := Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)
  let diag := Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)
  have hcard_swap : lower.card = upper.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hcard_diag : diag.card = q := by
    have heq : diag = Finset.univ.image (fun i : Fin q => (i, i)) := by
      ext ⟨i, j⟩
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; subst h; exact ⟨i, rfl⟩
      · rintro ⟨k, hk⟩
        have h1 := congrArg Prod.fst hk
        have h2 := congrArg Prod.snd hk
        exact h1.symm.trans h2
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have hdisj_ul : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj_uld : Disjoint (upper ∪ lower) diag := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [upper, lower, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt h2
    · exact ne_of_gt hgt h2
  have hunion : (upper ∪ lower) ∪ diag = (Finset.univ : Finset (Fin q × Fin q)) := by
    ext ⟨i, j⟩
    simp only [upper, lower, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htotal : (upper.card + lower.card) + diag.card = q * q := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_uld, Finset.card_union_of_disjoint hdisj_ul] at h1
    simpa [Fintype.card_prod, Fintype.card_fin] using h1
  have hmul : q * q = q * (q - 1) + q := by
    cases q with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  change 2 * upper.card = q * (q - 1)
  omega

/-- Set of secrets `x : ZMod r` that trigger at least one non-trivial linear collision in a
`q`-query GGM transcript `L : Fin q → ZMod r × ZMod r`. -/
def ggmHitSet {r q : ℕ} [Fact r.Prime] (L : Fin q → ZMod r × ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun x : ZMod r =>
    ∃ i j : Fin q, i < j ∧ (L i).2 ≠ (L j).2 ∧
      (L i).1 + (L i).2 * x = (L j).1 + (L j).2 * x)

/-- **Concrete Shoup Finset collision bound (`ggm_hitSet_card_bound`)**:
for any `q`-query linear transcript `L : Fin q → ZMod r × ZMod r` over prime `r`,
the number of secrets triggering any non-trivial collision satisfies
`2 * (ggmHitSet L).card ≤ q * (q - 1)`. -/
theorem ggm_hitSet_card_bound {r q : ℕ} [Fact r.Prime] (L : Fin q → ZMod r × ZMod r) :
    2 * (ggmHitSet L).card ≤ q * (q - 1) := by
  let rootOf : Fin q × Fin q → ZMod r :=
    fun p => ((L p.2).1 - (L p.1).1) * ((L p.1).2 - (L p.2).2)⁻¹
  have hsub : ggmHitSet L ⊆ (strictPairs q).image rootOf := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, j, hij, hb, hcoll⟩
    rw [Finset.mem_image]
    refine ⟨(i, j), ?_, ?_⟩
    · simp [strictPairs, hij]
    · exact (ggm_collision_extract hb hcoll).symm
  have hle : (ggmHitSet L).card ≤ (strictPairs q).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := two_mul_card_strictPairs q
  omega

end ConcreteShoupCounting

section QueryLowerBounds

/-- **Shoup sub-`1/2` success barrier (`ggm_half_success_barrier`)**:
if `2 * hits ≤ q * (q - 1)` and `q * (q - 1) < r`, then `2 * hits < r` (collision probability `< 1/2`). -/
theorem ggm_half_success_barrier {r q hits : ℕ}
    (hbound : 2 * hits ≤ q * (q - 1)) (hsmall : q * (q - 1) < r) :
    2 * hits < r :=
  lt_of_le_of_lt hbound hsmall

/-- Concrete Finset form of the sub-`1/2` barrier: if `q * (q - 1) < r`, strictly fewer than
half of all secrets in `ZMod r` trigger a non-trivial collision in any `q`-query transcript `L`. -/
theorem ggm_finset_half_success_barrier {r q : ℕ} [Fact r.Prime]
    (L : Fin q → ZMod r × ZMod r) (hsmall : q * (q - 1) < r) :
    2 * (ggmHitSet L).card < r :=
  ggm_half_success_barrier (ggm_hitSet_card_bound L) hsmall

/-- **Quadratic / `Ω(√r)` query lower bound (`ggm_sqrt_query_lower_bound`)**:
if a `q`-query GGM adversary achieves at least `1/2` collision coverage (`r ≤ 2 * hits` with
`2 * hits ≤ q * (q - 1)`), then `r ≤ q * (q - 1) ≤ q ^ 2` and `Nat.sqrt r ≤ q`. -/
theorem ggm_sqrt_query_lower_bound {r q hits : ℕ}
    (hbound : 2 * hits ≤ q * (q - 1)) (hsucc : r ≤ 2 * hits) :
    r ≤ q * (q - 1) ∧ r ≤ q ^ 2 ∧ Nat.sqrt r ≤ q := by
  have h1 : r ≤ q * (q - 1) := le_trans hsucc hbound
  have h2 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h3 : r ≤ q ^ 2 := le_trans h1 h2
  have h4 : Nat.sqrt r ≤ q := by
    have hs := Nat.sqrt_le_sqrt (by rwa [sq] at h3 : r ≤ q * q)
    rwa [Nat.sqrt_eq q] at hs
  exact ⟨h1, h3, h4⟩

/-- General `1 / c` success-threshold query lower bound:
if `r ≤ c * hits` and `2 * hits ≤ q * (q - 1)`, then `2 * r ≤ c * q ^ 2`. -/
theorem ggm_general_query_lower_bound {r q hits c : ℕ}
    (hbound : 2 * hits ≤ q * (q - 1)) (hsucc : r ≤ c * hits) :
    2 * r ≤ c * q ^ 2 := by
  have h1 : 2 * r ≤ c * (2 * hits) := by
    have := Nat.mul_le_mul_left 2 hsucc
    linarith
  have h2 : c * (2 * hits) ≤ c * (q * (q - 1)) := Nat.mul_le_mul_left c hbound
  have h3 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h4 : c * (q * (q - 1)) ≤ c * q ^ 2 := Nat.mul_le_mul_left c h3
  exact le_trans h1 (le_trans h2 h4)

end QueryLowerBounds

section MultiTargetGGM

/-- **Multi-target (`N`-target) GGM barrier (`ggm_multi_target_barrier`)**:
when an adversary faces `N` independent targets with total union-bound coverage
`2 * hits ≤ N * (q * (q - 1))`, if `N * (q * (q - 1)) < r`, then `2 * hits < r`. -/
theorem ggm_multi_target_barrier {r N q hits : ℕ}
    (hbound : 2 * hits ≤ N * (q * (q - 1))) (hsmall : N * (q * (q - 1)) < r) :
    2 * hits < r :=
  lt_of_le_of_lt hbound hsmall

/-- Union of hit sets across `N` target transcripts `L : Fin N → Fin q → ZMod r × ZMod r`. -/
def ggmMultiHitSet {r N q : ℕ} [Fact r.Prime] (L : Fin N → Fin q → ZMod r × ZMod r) :
    Finset (ZMod r) :=
  Finset.univ.biUnion (fun t : Fin N => ggmHitSet (L t))

/-- Concrete Finset multi-target union bound:
`2 * (ggmMultiHitSet L).card ≤ N * (q * (q - 1))`, and if `N * (q * (q - 1)) < r`
then `2 * (ggmMultiHitSet L).card < r`. -/
theorem ggm_multi_target_finset_barrier {r N q : ℕ} [Fact r.Prime]
    (L : Fin N → Fin q → ZMod r × ZMod r) :
    2 * (ggmMultiHitSet L).card ≤ N * (q * (q - 1)) ∧
      (N * (q * (q - 1)) < r → 2 * (ggmMultiHitSet L).card < r) := by
  have hcard_le : (ggmMultiHitSet L).card ≤ ∑ t : Fin N, (ggmHitSet (L t)).card :=
    Finset.card_biUnion_le
  have h2 : 2 * (ggmMultiHitSet L).card ≤ N * (q * (q - 1)) := by
    calc
      2 * (ggmMultiHitSet L).card
          ≤ 2 * ∑ t : Fin N, (ggmHitSet (L t)).card := Nat.mul_le_mul_left 2 hcard_le
      _ = ∑ t : Fin N, (2 * (ggmHitSet (L t)).card) := Finset.mul_sum _ _ _
      _ ≤ ∑ _t : Fin N, (q * (q - 1)) :=
            Finset.sum_le_sum (fun t _ => ggm_hitSet_card_bound (L t))
      _ = N * (q * (q - 1)) := by simp
  exact ⟨h2, fun hsmall => ggm_multi_target_barrier h2 hsmall⟩

/-- **Multi-target `Ω(√(r / N))` query lower bound (`ggm_multi_target_sqrt_lower_bound`)**:
if `r ≤ 2 * hits` and `2 * hits ≤ N * (q * (q - 1))`, then `r ≤ N * q ^ 2`. -/
theorem ggm_multi_target_sqrt_lower_bound {r N q hits : ℕ}
    (hbound : 2 * hits ≤ N * (q * (q - 1))) (hsucc : r ≤ 2 * hits) :
    r ≤ N * (q * (q - 1)) ∧ r ≤ N * q ^ 2 := by
  have h1 : r ≤ N * (q * (q - 1)) := le_trans hsucc hbound
  have h2 : q * (q - 1) ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
  exact ⟨h1, le_trans h1 (Nat.mul_le_mul_left N h2)⟩

end MultiTargetGGM

end ShoupGGM
