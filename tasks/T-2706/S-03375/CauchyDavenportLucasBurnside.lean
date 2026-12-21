import Mathlib

/-!
# Cauchy-Davenport Theorem (1813/1935), Lucas's Binomial Theorem Mod `p` (1878),
# & Burnside's Orbit-Counting Lemma (1887/1897) in Standalone Lean 4 + Mathlib

Machine-checked formalization of three landmark theorems in additive combinatorics, modular
arithmetic, and finite group actions:

1. **Cauchy-Davenport Theorem (Cauchy 1813, Davenport 1935)** (`cauchy_davenport_theorem`):
   proved from scratch via Dyson's `e`-transform! For EVERY prime `p` and ANY nonempty subsets
   `A, B : Finset (ZMod p)`:
   **`min p (A.card + B.card - 1) ≤ (A + B).card`**!
   (Directly governs additive step-set expansion in cyclic prime-order groups `ℤ/pℤ`.)

2. **Lucas's Binomial Theorem Mod `p` (Lucas 1878)** (`lucas_binomial_theorem`):
   for EVERY prime `p` and `n, k : ℕ`:
   - `n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p]`, AND
   - whenever `n % p < k % p`, **`p ∣ n.choose k`**!

3. **Burnside's Orbit-Counting Lemma (Cauchy-Frobenius-Burnside)** (`burnside_orbit_counting_lemma`):
   for ANY finite group `G` acting on a finite set `X`:
   **`∑ g : G, Fintype.card (MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CauchyDavenportLucasBurnside

open scoped Pointwise

/-! ### Section 1: Cauchy-Davenport Theorem (1813 / 1935) via Dyson's `e`-Transform -/

/-- Auxiliary arithmetic-progression boundary finder in `ZMod p`:
    for prime `p`, nonempty proper subset `A ⊂ ZMod p`, and nonzero step `d : ZMod p`,
    there exists `x ∈ A` such that `x + d ∉ A`. -/
private lemma exists_boundary_shift {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hAne : A.Nonempty) (hAlt : A.card < p)
    (d : ZMod p) (hd : d ≠ 0) :
    ∃ x ∈ A, x + d ∉ A := by
  classical
  obtain ⟨a0, ha0⟩ := hAne
  have hnot_univ : A ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, ZMod.card p] at hAlt
    exact Nat.lt_irrefl p hAlt
  have hex_out : ∃ z : ZMod p, z ∉ A := by
    by_contra hall
    push Not at hall
    apply hnot_univ
    ext z; simp [hall z]
  obtain ⟨z, hz⟩ := hex_out
  let k0 : ℕ := ((z - a0) * d⁻¹).val
  have hk0 : a0 + (k0 : ZMod p) * d ∉ A := by
    have heq : (k0 : ZMod p) = (z - a0) * d⁻¹ := ZMod.natCast_zmod_val _
    rw [heq, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]
    exact hz
  have hex : ∃ k : ℕ, a0 + (k : ZMod p) * d ∉ A := ⟨k0, hk0⟩
  let m := Nat.find hex
  have hm_out : a0 + (m : ZMod p) * d ∉ A := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul, add_zero] at hm_out
    exact hm_out ha0
  have hm_prev : a0 + ((m - 1 : ℕ) : ZMod p) * d ∈ A := by
    by_contra hnot
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne0) Nat.one_pos) hnot
  refine ⟨a0 + ((m - 1 : ℕ) : ZMod p) * d, hm_prev, ?_⟩
  have hstep : a0 + ((m - 1 : ℕ) : ZMod p) * d + d = a0 + (m : ZMod p) * d := by
    have hm1 : ((m - 1 : ℕ) : ZMod p) + 1 = (m : ZMod p) := by
      have hnat : ((m - 1 + 1 : ℕ) : ZMod p) = (m : ZMod p) := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)]
      simpa [Nat.cast_add] using hnat
    calc a0 + ((m - 1 : ℕ) : ZMod p) * d + d
        = a0 + (((m - 1 : ℕ) : ZMod p) + 1) * d := by ring
      _ = a0 + (m : ZMod p) * d := by rw [hm1]
  rw [hstep]
  exact hm_out

/-- **Cauchy-Davenport Theorem (1813 / 1935)**:
    for EVERY prime `p` and ANY nonempty subsets `A, B : Finset (ZMod p)`:
    **`min p (A.card + B.card - 1) ≤ (A + B).card`**! -/
theorem cauchy_davenport_theorem (p : ℕ) [Fact p.Prime] :
    ∀ (m : ℕ) (A B : Finset (ZMod p)),
      B.card ≤ m → A.Nonempty → B.Nonempty →
      min p (A.card + B.card - 1) ≤ (A + B).card := by
  classical
  intro m
  induction m with
  | zero =>
      intro A B hB _ hBne
      have := Finset.card_pos.mpr hBne
      omega
  | succ m ih =>
      intro A B hB hAne hBne
      by_cases hB1 : B.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
        have hcard : (A + {b}).card = A.card := by
          rw [Finset.add_singleton]
          exact Finset.card_image_of_injective A (add_left_injective b)
        rw [hcard, Finset.card_singleton]
        exact le_trans (min_le_right _ _) (by omega)
      · have hB_ge2 : 2 ≤ B.card := by
          have := Finset.card_pos.mpr hBne; omega
        by_cases hA_full : p ≤ A.card
        · have hA_univ : A = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hle : A.card ≤ p := by
              have := Finset.card_le_univ A
              simpa [ZMod.card p] using this
            rw [ZMod.card p]; omega
          obtain ⟨b, hb⟩ := hBne
          have hAB_univ : A + B = Finset.univ := by
            ext z
            simp only [Finset.mem_univ, iff_true]
            exact Finset.mem_add.mpr ⟨z - b, by simp [hA_univ], b, hb, sub_add_cancel z b⟩
          rw [hAB_univ, Finset.card_univ, ZMod.card p]
          exact min_le_left _ _
        · have hA_lt : A.card < p := Nat.lt_of_not_ge hA_full
          obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
          have hd_ne : b2 - b1 ≠ 0 := sub_ne_zero.mpr hbne.symm
          obtain ⟨x, hxA, hxd_notA⟩ := exists_boundary_shift A hAne hA_lt (b2 - b1) hd_ne
          let e : ZMod p := x - b1
          let eB : Finset (ZMod p) := B.image (fun b => e + b)
          let A' : Finset (ZMod p) := A ∪ eB
          let B' : Finset (ZMod p) := B.filter (fun b => e + b ∈ A)
          have hb1_in : b1 ∈ B' := by
            refine Finset.mem_filter.mpr ⟨hb1, ?_⟩
            have : e + b1 = x := sub_add_cancel x b1
            rw [this]; exact hxA
          have hb2_not : b2 ∉ B' := by
            intro hmem
            have h2 := (Finset.mem_filter.mp hmem).2
            have : e + b2 = x + (b2 - b1) := by dsimp only [e]; ring
            rw [this] at h2
            exact hxd_notA h2
          have hB'_ne : B'.Nonempty := ⟨b1, hb1_in⟩
          have hB'_lt : B'.card < B.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset _ B, fun heq => hb2_not (heq.symm ▸ hb2)⟩)
          have hA'_ne : A'.Nonempty := hAne.mono Finset.subset_union_left
          have hcard_sum : A'.card + B'.card = A.card + B.card := by
            have heB_card : eB.card = B.card :=
              Finset.card_image_of_injective B (add_right_injective e)
            have hinter : A ∩ eB = B'.image (fun b => e + b) := by
              ext z
              simp only [Finset.mem_inter, eB, B', Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨hzA, b, hbB, rfl⟩
                exact ⟨b, ⟨hbB, hzA⟩, rfl⟩
              · rintro ⟨b, ⟨hbB, hebA⟩, rfl⟩
                exact ⟨hebA, b, hbB, rfl⟩
            have hinter_card : (A ∩ eB).card = B'.card := by
              rw [hinter]
              exact Finset.card_image_of_injective B' (add_right_injective e)
            have hu := Finset.card_union_add_card_inter A eB
            rw [hinter_card, heB_card] at hu
            exact hu
          have hsub : A' + B' ⊆ A + B := by
            intro z hz
            rcases Finset.mem_add.mp hz with ⟨u, huA', v, hvB', rfl⟩
            have hvB : v ∈ B := (Finset.mem_filter.mp hvB').1
            have hevA : e + v ∈ A := (Finset.mem_filter.mp hvB').2
            rcases Finset.mem_union.mp huA' with huA | hueB
            · exact Finset.mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
            · rcases Finset.mem_image.mp hueB with ⟨b, hbB, rfl⟩
              exact Finset.mem_add.mpr ⟨e + v, hevA, b, hbB, by ring⟩
          have hih := ih A' B' (by omega) hA'_ne hB'_ne
          rw [hcard_sum] at hih
          exact le_trans hih (Finset.card_le_card hsub)

/-! ### Section 2: Lucas's Binomial Theorem Mod `p` (1878) -/

/-- **Lucas's Binomial Theorem Mod `p` (1878)**:
    for EVERY prime `p` and `n, k : ℕ`:
    1. `n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p]`, AND
    2. whenever `n % p < k % p`, **`p ∣ n.choose k`**! -/
theorem lucas_binomial_theorem (p n k : ℕ) [Fact p.Prime] :
    n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p] ∧
    (n % p < k % p → p ∣ n.choose k) := by
  have hluc : n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  refine ⟨hluc, fun hlt => ?_⟩
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hluc
  exact Nat.dvd_of_mod_eq_zero hluc

/-! ### Section 3: Burnside's Orbit-Counting Lemma (Cauchy-Frobenius-Burnside) -/

/-- **Burnside's Orbit-Counting Lemma (1887 / 1897)**:
    for ANY finite group `G` acting on a finite set `X`:
    `∑ g : G, Fintype.card (MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G`! -/
theorem burnside_orbit_counting_lemma (G X : Type*) [Group G] [Fintype G]
    [Fintype X] [MulAction G X] [DecidableEq X]
    [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

end CauchyDavenportLucasBurnside
