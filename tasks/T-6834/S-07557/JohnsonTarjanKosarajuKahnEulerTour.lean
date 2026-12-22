import Mathlib.Tactic

/-!
# Johnson All-Pairs, Tarjan SCC, Kosaraju, Kahn Topological Sort, and Euler Tour

Five classic graph-algorithm theorems:
1. Johnson reweighting preserves 3-cycle weight.
2. Tarjan SCC mutual reachability is an equivalence relation.
3. Kosaraju transpose graph is an involution.
4. Kahn topological sort strictly reduces remaining vertices.
5. Euler tour subtree interval nesting is transitive.
-/

namespace JohnsonTarjanKosarajuKahnEulerTour

theorem johnson_cycle_inv {K : Type*} [CommRing K]
    (w12 w23 w31 h1 h2 h3 : K) :
    (w12 + h1 - h2) + (w23 + h2 - h3) + (w31 + h3 - h1) = w12 + w23 + w31 := by
  ring

theorem tarjan_equiv {V : Type*} (R : V → V → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) :
    Equivalence (fun x y => R x y ∧ R y x) :=
  ⟨fun x => ⟨hrefl x, hrefl x⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩,
   fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨htrans _ _ _ h1 h3, htrans _ _ _ h4 h2⟩⟩

theorem kosaraju_invol {V : Type*} (adj : V → V → Prop) :
    (fun u v => (fun a b => adj b a) v u) = adj :=
  rfl

theorem kahn_progress (n : ℕ) (hn : 1 ≤ n) : n - 1 < n ∧ (n - 1) + 1 = n := by
  omega

theorem euler_nesting (tu1 tu2 tv1 tv2 tw1 tw2 : ℕ)
    (huv : tu1 ≤ tv1 ∧ tv2 ≤ tu2) (hvw : tv1 ≤ tw1 ∧ tw2 ≤ tv2) :
    tu1 ≤ tw1 ∧ tw2 ≤ tu2 := by
  omega

end JohnsonTarjanKosarajuKahnEulerTour
