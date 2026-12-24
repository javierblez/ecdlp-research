import Mathlib

/-!
# T-7776 (D-05): Finite Group Homomorphism Kernel, Range, Fiber, and Quotient Cardinalities

Standalone Lean 4 + Mathlib formalization in namespace `FiniteGroupHomCard`:
For finite groups `G, H` and any group homomorphism `f : G →* H`:
1. `fiberEquivKerOfWitness` & `fiberEquivKer`: explicit bijection between any nonempty fiber
   `{x : G // f x = b}` (`b ∈ f.range`) and `f.ker`, yielding `card_fiber_eq_card_ker`.
2. `card_range_eq_card_quotient_ker`: `Fintype.card f.range = Fintype.card (G ⧸ f.ker)` via
   the First Isomorphism Theorem (`QuotientGroup.quotientKerEquivRange`).
3. `card_ker_mul_card_range`: `Fintype.card f.ker * Fintype.card f.range = Fintype.card G`
   (plus the fiber-partition sum identity `∑ b : f.range, card {x // f x = b} = card G`).
4. `card_ker_eq_one_iff_injective`: `Fintype.card f.ker = 1 ↔ Function.Injective f`.
-/

namespace FiniteGroupHomCard

open scoped Classical

/-- Constructive explicit bijection between the fiber `{x : G // f x = b}` over a witnessed
image `f x₀ = b` and the kernel `f.ker`, given by `x ↦ x₀⁻¹ * x` and `k ↦ x₀ * k`. -/
def fiberEquivKerOfWitness {G H : Type*} [Group G] [Group H] (f : G →* H)
    {x₀ : G} {b : H} (hx₀ : f x₀ = b) :
    {x : G // f x = b} ≃ f.ker where
  toFun x := ⟨x₀⁻¹ * x.1, by
    change f (x₀⁻¹ * x.1) = 1
    rw [map_mul, map_inv, hx₀, x.2, inv_mul_cancel]⟩
  invFun k := ⟨x₀ * k.1, by
    rw [map_mul, hx₀, (MonoidHom.mem_ker.mp k.2), mul_one]⟩
  left_inv x := Subtype.ext (by group)
  right_inv k := Subtype.ext (by group)

/-- Explicit bijection between any nonempty fiber `{x : G // f x = b}` (`b ∈ f.range`) and
the kernel `f.ker`. -/
noncomputable def fiberEquivKer {G H : Type*} [Group G] [Group H] (f : G →* H)
    {b : H} (hb : b ∈ f.range) :
    {x : G // f x = b} ≃ f.ker :=
  fiberEquivKerOfWitness f (Classical.choose_spec hb)

/-- Every nonempty fiber of a finite group homomorphism has the same cardinality as its kernel. -/
theorem card_fiber_eq_card_ker {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) {b : H} (hb : b ∈ f.range) :
    Fintype.card {x : G // f x = b} = Fintype.card f.ker :=
  Fintype.card_congr (fiberEquivKer f hb)

/-- By the First Isomorphism Theorem (`QuotientGroup.quotientKerEquivRange`), the range has the
same cardinality as the quotient `G ⧸ f.ker`. -/
theorem card_range_eq_card_quotient_ker {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card f.range = Fintype.card (G ⧸ f.ker) :=
  (Fintype.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv).symm

/-- Kernel-range cardinality product identity:
`Fintype.card f.ker * Fintype.card f.range = Fintype.card G`. -/
theorem card_ker_mul_card_range {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card f.ker * Fintype.card f.range = Fintype.card G := by
  rw [card_range_eq_card_quotient_ker, mul_comm]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  simpa only [Nat.card_eq_fintype_card] using hlag.symm

/-- Explicit fiber-sum partition identity: summing fiber cardinalities over `f.range` recovers
`Fintype.card G`. -/
theorem sum_card_fiber_eq_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    ∑ b : f.range, Fintype.card {x : G // f x = b.1} = Fintype.card G := by
  have hconst : ∀ b : f.range, Fintype.card {x : G // f x = b.1} = Fintype.card f.ker :=
    fun b => card_fiber_eq_card_ker f b.2
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm]
  exact card_ker_mul_card_range f

/-- Kernel cardinality equals `1` if and only if the kernel is the trivial subgroup `⊥`. -/
theorem card_ker_eq_one_iff_ker_eq_bot {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card f.ker = 1 ↔ f.ker = ⊥ := by
  constructor
  · intro h1
    rw [eq_bot_iff]
    intro x hx
    have hsub := Fintype.card_le_one_iff.mp (le_of_eq h1)
    have heq : (⟨x, hx⟩ : f.ker) = ⟨1, f.ker.one_mem⟩ := hsub ⟨x, hx⟩ ⟨1, f.ker.one_mem⟩
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val heq)
  · intro hbot
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨1, f.ker.one_mem⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    rw [hbot] at hx
    exact Subgroup.mem_bot.mp hx

/-- Injectivity criterion: `Fintype.card f.ker = 1 ↔ Function.Injective f`. -/
theorem card_ker_eq_one_iff_injective {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card f.ker = 1 ↔ Function.Injective f := by
  rw [card_ker_eq_one_iff_ker_eq_bot, MonoidHom.ker_eq_bot_iff]

/-- Packaged T-7776 main theorem combining all four finite group homomorphism cardinality
identities and the injectivity criterion. -/
theorem main {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (f : G →* H) :
    (∀ b : H, b ∈ f.range → Fintype.card {x : G // f x = b} = Fintype.card f.ker) ∧
    Fintype.card f.ker * Fintype.card f.range = Fintype.card G ∧
    Fintype.card f.range = Fintype.card (G ⧸ f.ker) ∧
    (Fintype.card f.ker = 1 ↔ Function.Injective f) :=
  ⟨fun _ hb => card_fiber_eq_card_ker f hb,
   card_ker_mul_card_range f,
   card_range_eq_card_quotient_ker f,
   card_ker_eq_one_iff_injective f⟩

end FiniteGroupHomCard
