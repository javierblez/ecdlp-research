import Mathlib.Tactic

/-!
# Stone Duality, Cantor-Schroder-Bernstein, Well-Ordering, Ordinal Arithmetic, and Frame/Locale

Five foundations, order-theory, and point-free topology theorems:
1. Stone duality indicator homomorphism maps set intersection to multiplication and complement to 1-f.
2. Cantor-Schroder-Bernstein yields a bijection from two mutual injections.
3. Well-ordering least-element principle: every nonempty set in a well-founded linear order has a min.
4. Ordinal addition non-commutativity witness on omega * a + b: 1 + omega = omega < omega + 1.
5. Frame/locale infinite distributivity: s inter (iUnion t) = iUnion (s inter t).
-/

namespace J0StoneDualityCantorSchroderWellOrderOrdinalFrame

/-- Stone duality indicator map: Set.indicator satisfies ring-Boolean homomorphism identities. -/
theorem stone_indicator_boolean_hom {X : Type*} (A B : Set X) (x : X) :
    let ind (S : Set X) (y : X) : ℕ := by classical exact if y ∈ S then 1 else 0
    ind (A ∩ B) x = ind A x * ind B x ∧ ind Aᶜ x = 1 - ind A x := by
  classical
  dsimp only
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Cantor-Schroder-Bernstein: mutual injections induce a bijection alpha -> beta. -/
theorem cantor_schroder_bernstein_bij {α β : Type*}
    (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg

/-- Well-ordering principle: every nonempty subset of a well-founded linear order has a least element. -/
theorem well_ordering_min_exists {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (s : Set α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  refine ⟨WellFounded.min wellFounded_lt s hs, WellFounded.min_mem wellFounded_lt s hs, ?_⟩
  intro x hx
  exact le_of_not_gt (fun hlt => WellFounded.not_lt_min wellFounded_lt s hx hlt)

/-- Ordinal addition (omega*a + b) is non-commutative: 1 + omega = omega < omega + 1. -/
theorem ordinal_add_noncomm_witness :
    let oadd (p q : ℕ × ℕ) : ℕ × ℕ := if q.1 = 0 then (p.1, p.2 + q.2) else q
    let olt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
    oadd (0, 1) (1, 0) = (1, 0) ∧ oadd (1, 0) (0, 1) = (1, 1) ∧
      olt (oadd (0, 1) (1, 0)) (oadd (1, 0) (0, 1)) := by
  dsimp only
  exact ⟨rfl, rfl, Or.inr ⟨rfl, by simp⟩⟩

/-- Frame/locale infinite meet-over-join distributivity on sets and finite distributive law. -/
theorem frame_locale_distributive {α X ι : Type*} [DistribLattice α]
    (a b c : α) (s : Set X) (t : ι → Set X) :
    s ∩ (⋃ i, t i) = ⋃ i, (s ∩ t i) ∧ a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  exact ⟨Set.inter_iUnion s t, inf_sup_left a b c⟩

end J0StoneDualityCantorSchroderWellOrderOrdinalFrame
