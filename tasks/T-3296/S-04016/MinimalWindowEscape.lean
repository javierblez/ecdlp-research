import Mathlib.Tactic

/-!
# Two-Register `L = 1` Equivalence and `|G| · J` Hazard Invariance for Confluent DP Pollard-Rho (D-01 / D-05)

Original Lean 4 + Mathlib formalization explaining the minimal-table / minimal-window
phenomena observed across `G_2` (`|G|=2`), `G_4` (`|G|=4`), and `G_6` (`|G|=6`):

1. `two_reg_bounce_avoids_lag2`: at any `lag = 2` bounce (`seq t = seq (t - 2)`),
   avoiding the 2-register set `{seq t, seq (t - 1)}` (`L = 1`) identically avoids
   `seq (t - 2)` too (`L = 1` and `L = 2` coincide on every `lag = 2` escape).
2. `two_reg_excludes_p1_p2_p3`: under `L = 1` avoidance at a `lag = 2` bounce (`t ≥ 2`),
   no period `p ∈ {1, 2, 3}` can close at `t + 1`.
3. `five_reg_excludes_p1_to_p5`: under `L = 4` avoidance (`0 ≤ l ≤ 4`, `t ≥ 4`),
   no period `p ∈ {1, 2, 3, 4, 5}` can close at `t + 1` (excluding both `P = 2`
   escape-locks and `P = 4` `u * v = -1` affine involutions).
4. `product_GJ_hazard_invariance`: whenever `g1 * J1 = g2 * J2` (with `g1, g2, J1, J2 ≥ 1`),
   the exact rational 2-cycle bounce hazards `1 / (g1 * J1)` and `1 / (g2 * J2)` and
   non-confluent penalty factors `sqrt(1 + 2^DB / (g * J))` are identical
   (explaining `(G_2, J=16) ≡ (G_4, J=8)` at `|G|·J = 32` and `(G_2, J=32) ≡ (G_4, J=16)` at `64`).
5. `forb_card_window_bound`: the forbidden window `{seq (t - l) | l ≤ L}` has cardinality
   at most `L + 1`.
6. `window_escape_exists_general`: if every fiber of `π : Fin J → S` has size `≤ g_ord`
   and `g_ord * (L + 1) < J`, there exists `j : Fin J` strictly outside the `(L + 1)`-state window.
7. `lag2_escape_exists_two_reg`: at a `lag = 2` bounce, `forb = {seq t, seq (t - 1)}` has
   size `≤ 2`, so `2 * g_ord < J` guarantees an escaping jump avoiding `P ∈ {1, 2, 3}`.
-/

namespace MinimalWindowEscape

/-- **1. `L = 1` ≡ `L = 2` on every `lag = 2` bounce**:
if `seq t = seq (t - 2)`, then avoiding `seq t` and `seq (t - 1)` automatically avoids `seq (t - 2)`. -/
theorem two_reg_bounce_avoids_lag2 {S : Type*} (seq : ℕ → S) (t : ℕ)
    (hbounce : seq t = seq (t - 2))
    (hne0 : seq (t + 1) ≠ seq t)
    (hne1 : seq (t + 1) ≠ seq (t - 1)) :
    seq (t + 1) ≠ seq t ∧ seq (t + 1) ≠ seq (t - 1) ∧ seq (t + 1) ≠ seq (t - 2) := by
  refine ⟨hne0, hne1, ?_⟩
  rwa [← hbounce]

/-- **2. Two-register (`L = 1`) exclusion of `P ∈ {1, 2, 3}` on every `lag = 2` bounce**. -/
theorem two_reg_excludes_p1_p2_p3 {S : Type*} (seq : ℕ → S) (t p : ℕ)
    (ht : 2 ≤ t) (hp1 : 1 ≤ p) (hp2 : p ≤ 3)
    (hbounce : seq t = seq (t - 2))
    (hne0 : seq (t + 1) ≠ seq t)
    (hne1 : seq (t + 1) ≠ seq (t - 1)) :
    seq (t + 1) ≠ seq (t + 1 - p) := by
  have h := two_reg_bounce_avoids_lag2 seq t hbounce hne0 hne1
  interval_cases p
  · simpa using h.1
  · have heq : t + 1 - 2 = t - 1 := by omega
    rw [heq]; exact h.2.1
  · have heq : t + 1 - 3 = t - 2 := by omega
    rw [heq]; exact h.2.2

/-- **3. Five-register (`L = 4`) exclusion of `P ∈ {1, 2, 3, 4, 5}`**
(kills both `P = 2` escape-lock and `P = 4` `u * v = -1` affine involution). -/
theorem five_reg_excludes_p1_to_p5 {S : Type*} (seq : ℕ → S) (t p : ℕ)
    (ht : 4 ≤ t) (hp1 : 1 ≤ p) (hp2 : p ≤ 5)
    (havoid : ∀ l ≤ 4, seq (t + 1) ≠ seq (t - l)) :
    seq (t + 1) ≠ seq (t + 1 - p) := by
  have heq : t + 1 - p = t - (p - 1) := by omega
  rw [heq]
  exact havoid (p - 1) (by omega)

/-- **4. Exact `|G| · J` hazard and non-confluent penalty invariance**. -/
theorem product_GJ_hazard_invariance {g1 J1 g2 J2 DB : ℕ}
    (hprod : g1 * J1 = g2 * J2) :
    (1 : ℝ) / ((g1 : ℝ) * (J1 : ℝ)) = (1 : ℝ) / ((g2 : ℝ) * (J2 : ℝ)) ∧
    Real.sqrt (1 + (2 : ℝ) ^ DB / ((g1 : ℝ) * (J1 : ℝ))) =
      Real.sqrt (1 + (2 : ℝ) ^ DB / ((g2 : ℝ) * (J2 : ℝ))) := by
  have hr : (g1 : ℝ) * (J1 : ℝ) = (g2 : ℝ) * (J2 : ℝ) := by exact_mod_cast hprod
  rw [hr]
  exact ⟨rfl, rfl⟩

/-- Corollary: `(G_2, J=16)` and `(G_4, J=8)` share identical hazard `1/32`;
`(G_2, J=32)` and `(G_4, J=16)` share identical hazard `1/64`. -/
theorem g2_j16_equiv_g4_j8 (DB : ℕ) :
    Real.sqrt (1 + (2 : ℝ) ^ DB / (2 * 16)) =
      Real.sqrt (1 + (2 : ℝ) ^ DB / (4 * 8)) ∧
    Real.sqrt (1 + (2 : ℝ) ^ DB / (2 * 32)) =
      Real.sqrt (1 + (2 : ℝ) ^ DB / (4 * 16)) := by
  constructor
  · have := (product_GJ_hazard_invariance (g1 := 2) (J1 := 16) (g2 := 4) (J2 := 8) (DB := DB) (by norm_num)).2
    simpa using this
  · have := (product_GJ_hazard_invariance (g1 := 2) (J1 := 32) (g2 := 4) (J2 := 16) (DB := DB) (by norm_num)).2
    simpa using this

/-- **5. Cardinality bound for the `(L + 1)`-state history window**. -/
theorem forb_card_window_bound {S : Type*} [DecidableEq S] (seq : ℕ → S) (t L : ℕ) :
    ((Finset.range (L + 1)).image (fun l => seq (t - l))).card ≤ L + 1 := by
  calc ((Finset.range (L + 1)).image (fun l => seq (t - l))).card
      ≤ (Finset.range (L + 1)).card := Finset.card_image_le
    _ = L + 1 := Finset.card_range (L + 1)

/-- **6. General window-avoidance pigeonhole**: `g_ord * (L + 1) < J` guarantees an
escaping candidate outside the `(L + 1)`-state window `{seq (t - l) | l ≤ L}`. -/
theorem window_escape_exists_general {S : Type*} [DecidableEq S] {g_ord J L : ℕ}
    (π : Fin J → S) (seq : ℕ → S) (t : ℕ)
    (hfiber : ∀ y : S, (Finset.univ.filter (fun j : Fin J => π j = y)).card ≤ g_ord)
    (hJ : g_ord * (L + 1) < J) :
    ∃ j : Fin J, ∀ l ≤ L, π j ≠ seq (t - l) := by
  set forb : Finset S := (Finset.range (L + 1)).image (fun l => seq (t - l))
  have hforb : forb.card ≤ L + 1 := forb_card_window_bound seq t L
  have hex : ∃ j : Fin J, π j ∉ forb := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (Fin J)) ⊆
        forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y)) := by
      intro j _
      exact Finset.mem_biUnion.mpr ⟨π j, h j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hcard : J ≤ g_ord * (L + 1) := by
      calc J = (Finset.univ : Finset (Fin J)).card := by simp
        _ ≤ (forb.biUnion (fun y => Finset.univ.filter (fun j : Fin J => π j = y))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ forb, (Finset.univ.filter (fun j : Fin J => π j = y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ forb, g_ord := Finset.sum_le_sum (fun y _ => hfiber y)
        _ = forb.card * g_ord := by simp
        _ ≤ (L + 1) * g_ord := Nat.mul_le_mul_right g_ord hforb
        _ = g_ord * (L + 1) := by ring
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun l hl heq => hj ?_⟩
  exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (by omega), heq.symm⟩

/-- **7. Two-register (`L = 1`) pigeonhole at any `lag = 2` bounce**:
`2 * g_ord < J` guarantees an escaping jump avoiding `{seq t, seq (t - 1), seq (t - 2)}`. -/
theorem lag2_escape_exists_two_reg {S : Type*} [DecidableEq S] {g_ord J : ℕ}
    (π : Fin J → S) (seq : ℕ → S) (t : ℕ)
    (hbounce : seq t = seq (t - 2))
    (hfiber : ∀ y : S, (Finset.univ.filter (fun j : Fin J => π j = y)).card ≤ g_ord)
    (hJ : 2 * g_ord < J) :
    ∃ j : Fin J, π j ≠ seq t ∧ π j ≠ seq (t - 1) ∧ π j ≠ seq (t - 2) := by
  obtain ⟨j, hj⟩ := window_escape_exists_general π seq t (L := 1) hfiber (by simpa [mul_comm] using hJ)
  have h0 : π j ≠ seq t := by simpa using hj 0 (by omega)
  have h1 : π j ≠ seq (t - 1) := hj 1 (by omega)
  refine ⟨j, h0, h1, ?_⟩
  rwa [← hbounce]

end MinimalWindowEscape
