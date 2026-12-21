import Mathlib

namespace R107_2_SidonEnergy

/-- Pigeonhole obstruction for modular Sidon sets in `ZMod r`:
if `S : Finset (ZMod r)` has all ordered off-diagonal differences `a - b` (`a ≠ b`)
distinct and nonzero, then `S.card * (S.card - 1) ≤ r - 1`. -/
theorem sidon_pigeonhole_obstruction
    (r : ℕ) [NeZero r] (S : Finset (ZMod r))
    (hsidon : Set.InjOn (fun p : ZMod r × ZMod r => p.1 - p.2)
      (S.offDiag : Set (ZMod r × ZMod r))) :
    S.card * (S.card - 1) ≤ r - 1 := by
  have hsub : S.offDiag.image (fun p => p.1 - p.2) ⊆ Finset.univ.erase (0 : ZMod r) := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    rw [Finset.mem_erase]
    refine ⟨sub_ne_zero.mpr hab.2.2, Finset.mem_univ _⟩
  have hcard_img : (S.offDiag.image (fun p => p.1 - p.2)).card = S.offDiag.card :=
    Finset.card_image_of_injOn hsidon
  have hle : S.offDiag.card ≤ (Finset.univ.erase (0 : ZMod r)).card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have herase : (Finset.univ.erase (0 : ZMod r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

/-- Trivial-quadruple lower bound on additive energy `E(S) = |{(a,b,c,d) ∈ S⁴ | a + b = c + d}|`:
for any finite set `S` in an `AddCommGroup`, `2 * S.card^2 - S.card ≤ E(S)`, with equality
precisely for Sidon sets. -/
theorem additive_energy_lower_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) :
    2 * S.card * S.card - S.card ≤
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let Eset := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let T1 : Finset ((G × G) × (G × G)) := (S ×ˢ S).image (fun p => (p, p))
  let T2 : Finset ((G × G) × (G × G)) := S.offDiag.image (fun p => (p, (p.2, p.1)))
  have hT1_sub : T1 ⊆ Eset := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hab, hab⟩, rfl⟩
  have hT2_sub : T2 ⊆ Eset := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨⟨hab.1, hab.2.1⟩, ⟨hab.2.1, hab.1⟩⟩, add_comm a b⟩
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_image] at hq1 hq2
    rcases hq1 with ⟨⟨a, b⟩, _, rfl⟩
    rcases hq2 with ⟨⟨c, d⟩, hcd, heq⟩
    rw [Finset.mem_offDiag] at hcd
    have h1 : c = a ∧ d = b := Prod.mk.inj (Prod.mk.inj heq).1
    have h2 : d = a ∧ c = b := Prod.mk.inj (Prod.mk.inj heq).2
    exact hcd.2.2 (h1.1.trans h2.1.symm)
  have hcard1 : T1.card = S.card * S.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product]
  have hcard2 : T2.card = S.card * S.card - S.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.offDiag_card]
  have hunion : (T1 ∪ T2).card ≤ Eset.card :=
    Finset.card_le_card (Finset.union_subset hT1_sub hT2_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hunion
  have hsq : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
  have h2 : 2 * S.card * S.card = S.card * S.card + S.card * S.card := by ring
  rw [h2, Nat.add_sub_assoc hsq]
  exact hunion

/-- Fourth-moment spectral lower bound from additive energy:
if `m^4 * M4 = r * E` and `2*m^2 - m ≤ E`, then `r * (2*m^2 - m) ≤ m^4 * M4`. -/
theorem fourth_moment_lower_bound (r m E : ℕ) (M4 : ℚ)
    (hid : (m : ℚ) ^ 4 * M4 = (r : ℚ) * (E : ℚ))
    (hE : 2 * m * m - m ≤ E) :
    (r : ℚ) * ((2 * m * m - m : ℕ) : ℚ) ≤ (m : ℚ) ^ 4 * M4 := by
  rw [hid]
  have hEq : ((2 * m * m - m : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE
  have hr : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  exact mul_le_mul_of_nonneg_left hEq hr

end R107_2_SidonEnergy
