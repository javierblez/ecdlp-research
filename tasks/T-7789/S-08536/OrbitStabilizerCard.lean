import Mathlib

open scoped Classical

namespace OrbitStabilizerCard

/-- Orbit-stabilizer equivalence: the orbit of `b` is the quotient of `G` by the
stabilizer of `b`. -/
noncomputable def orbitQuotientEquiv (G X : Type*) [Group G] [MulAction G X] (b : X) :
    MulAction.orbit G b ≃ G ⧸ MulAction.stabilizer G b :=
  MulAction.orbitEquivQuotientStabilizer G b

theorem card_quotient_stabilizer_eq_card_orbit (G X : Type*) [Group G]
    [MulAction G X] [Fintype G] [Fintype X] (b : X) :
    Fintype.card (G ⧸ MulAction.stabilizer G b) =
      Fintype.card (MulAction.orbit G b) := by
  classical
  exact Fintype.card_congr (orbitQuotientEquiv G X b).symm

/-- Orbit-stabilizer product formula for a finite acting group on a finite set. -/
theorem card_orbit_mul_card_stabilizer {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (b : X) :
    Fintype.card (MulAction.orbit G b) *
        Fintype.card (MulAction.stabilizer G b) = Fintype.card G := by
  classical
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G b

/-- Every orbit cardinality divides the group order. -/
theorem card_orbit_dvd_card_group {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (b : X) :
    Fintype.card (MulAction.orbit G b) ∣ Fintype.card G := by
  classical
  have h := card_orbit_mul_card_stabilizer (G := G) (X := X) b
  exact ⟨Fintype.card (MulAction.stabilizer G b), h.symm⟩

/-- The stabilizer of `b` is in explicit bijection with the fiber of the orbit
map `g ↦ g • b` over `b`. -/
noncomputable def stabilizerEquivFiber {G X : Type*} [Group G] [MulAction G X]
    (b : X) : MulAction.stabilizer G b ≃ {g : G // g • b = b} :=
  { toFun := fun h => ⟨h.1, h.2⟩
    invFun := fun g => ⟨g.1, g.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem card_stabilizer_eq_card_fiber {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (b : X) :
    Fintype.card (MulAction.stabilizer G b) =
      Fintype.card {g : G // g • b = b} := by
  classical
  exact Fintype.card_congr (stabilizerEquivFiber b)

end OrbitStabilizerCard
