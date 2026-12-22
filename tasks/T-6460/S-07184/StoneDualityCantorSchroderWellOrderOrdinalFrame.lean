import Mathlib.Tactic

/-!
# Stone Duality, Cantor-Schroder-Bernstein, Well-Ordering, Ordinal Arithmetic, and Frame/Locale

Five foundations, order-theory, and point-free topology theorems:
1. Stone duality indicator homomorphism on intersections and complements.
2. Cantor-Schroder-Bernstein bijection from two injections.
3. Well-ordering least-element existence on nonempty sets.
4. Ordinal addition non-commutativity witness: 1 + omega = omega < omega + 1.
5. Frame/locale infinite meet-over-join distributivity on sets and finite distributive law.
-/

namespace StoneDualityCantorSchroderWellOrderOrdinalFrame

/-- Stone duality indicator map respects intersection and complement. -/
theorem stone_indicator_hom {X : Type*} (A B : Set X) (x : X) :
    let ind (S : Set X) (y : X) : ℕ := by classical exact if y ∈ S then 1 else 0
    ind (A ∩ B) x = ind A x * ind B x ∧ ind Aᶜ x = 1 - ind A x := by
  classical
  dsimp only
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Cantor-Schroder-Bernstein yields a bijection from mutual injections. -/
theorem csb_bijection {α β : Type*}
    (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg

/-- Well-ordering least-element existence in any well-founded linear order. -/
theorem well_order_least {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (s : Set α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  refine ⟨WellFounded.min wellFounded_lt s hs, WellFounded.min_mem wellFounded_lt s hs, ?_⟩
  intro x hx
  exact le_of_not_gt (fun hlt => WellFounded.not_lt_min wellFounded_lt s hx hlt)

/-- Ordinal addition (omega*a + b) non-commutativity witness: 1 + omega < omega + 1. -/
theorem ordinal_add_noncomm :
    let oadd (p q : ℕ × ℕ) : ℕ × ℕ := if q.1 = 0 then (p.1, p.2 + q.2) else q
    let olt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
    oadd (0, 1) (1, 0) = (1, 0) ∧ oadd (1, 0) (0, 1) = (1, 1) ∧
      olt (oadd (0, 1) (1, 0)) (oadd (1, 0) (0, 1)) := by
  dsimp only
  exact ⟨rfl, rfl, Or.inr ⟨rfl, by simp⟩⟩

/-- Frame/locale infinite meet-over-join distributivity and finite distributive law. -/
theorem frame_infinite_dist {α X ι : Type*} [DistribLattice α]
    (a b c : α) (s : Set X) (t : ι → Set X) :
    s ∩ (⋃ i, t i) = ⋃ i, (s ∩ t i) ∧ a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
  ⟨Set.inter_iUnion s t, inf_sup_left a b c⟩

end StoneDualityCantorSchroderWellOrderOrdinalFrame
