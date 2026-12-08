import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace WeakSidonBound

variable {K : Type*} [Field K] [DecidableEq K]

/-- Sums of two distinct elements determine the pair up to order. -/
def WeakSidon (S : Finset K) : Prop :=
  ∀ ⦃a b c d : K⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≠ b → c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Starting points of pairs whose second point is displaced by `d`. -/
def starts (S : Finset K) (d : K) : Finset K := S.filter fun b => b + d ∈ S

/-- Centers of progressions with neighbors displaced by `-d` and `d`. -/
def centers (S : Finset K) (d : K) : Finset K := S.filter fun c => c - d ∈ S ∧ c + d ∈ S

theorem mem_starts {S : Finset K} {d b : K} :
    b ∈ starts S d ↔ b ∈ S ∧ b + d ∈ S := Finset.mem_filter

theorem mem_centers {S : Finset K} {d c : K} :
    c ∈ centers S d ↔ c ∈ S ∧ c - d ∈ S ∧ c + d ∈ S := Finset.mem_filter

/-- Distinct pairs with the same nonzero displacement share an endpoint. -/
theorem starts_overlap (S : Finset K) (hs : WeakSidon S) {d u v : K}
    (hd : d ≠ 0) (hu : u ∈ starts S d) (hv : v ∈ starts S d) (huv : u ≠ v) :
    v = u + d ∨ u = v + d := by
  obtain ⟨hu₀, hu₁⟩ := mem_starts.mp hu
  obtain ⟨hv₀, hv₁⟩ := mem_starts.mp hv
  by_contra h
  have hleft : v ≠ u + d := fun heq => h (Or.inl heq)
  have hright : u ≠ v + d := fun heq => h (Or.inr heq)
  have hsum : u + (v + d) = v + (u + d) := by ac_rfl
  rcases hs hu₀ hv₁ hv₀ hu₁ hright hleft hsum with hpair | hswap
  · exact huv hpair.1
  · have heq : u + d = u + 0 := by simpa only [add_zero] using hswap.1.symm
    exact hd (add_left_cancel heq)

/-- Two consecutive starts supply a center at their shared endpoint. -/
theorem consecutive_start_mem_centers (S : Finset K) {d u v : K}
    (hu : u ∈ starts S d) (hv : v ∈ starts S d) (h : v = u + d) :
    v ∈ centers S d := by
  obtain ⟨hu₀, _⟩ := mem_starts.mp hu
  obtain ⟨hv₀, hv₁⟩ := mem_starts.mp hv
  refine mem_centers.mpr ⟨hv₀, ?_, hv₁⟩
  rw [h, add_sub_cancel_right]
  exact hu₀

/-- Every start beyond a fixed first choice injects into the set of centers. -/
theorem card_starts_le_centers_add_one (S : Finset K) (hs : WeakSidon S) {d : K}
    (hd : d ≠ 0) : (starts S d).card ≤ (centers S d).card + 1 := by
  by_cases hn : (starts S d).Nonempty
  · obtain ⟨u, hu⟩ := hn
    let f (v : K) : K := if v = u + d then v else u
    have hmap : Set.MapsTo f ((starts S d).erase u : Set K) (centers S d : Set K) := by
      intro v hv
      change f v ∈ centers S d
      obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hv
      by_cases h : v = u + d
      · simpa only [f, ite_eq_left h] using consecutive_start_mem_centers S hu hv h
      · have hother := (starts_overlap S hs hd hu hv hvu.symm).resolve_left h
        simpa only [f, ite_eq_right h] using consecutive_start_mem_centers S hv hu hother
    have hinj : Set.InjOn f ((starts S d).erase u : Set K) := by
      intro x hx y hy heq
      obtain ⟨hxu, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hyu, hy⟩ := Finset.mem_erase.mp hy
      by_cases hxd : x = u + d <;> by_cases hyd : y = u + d
      · exact hxd.trans hyd.symm
      · exact (hxu (by simpa only [f, ite_eq_left hxd, ite_eq_right hyd] using heq)).elim
      · exact (hyu (by simpa only [f, ite_eq_right hxd, ite_eq_left hyd] using heq.symm)).elim
      · have hx' := (starts_overlap S hs hd hu hx hxu.symm).resolve_left hxd
        have hy' := (starts_overlap S hs hd hu hy hyu.symm).resolve_left hyd
        exact add_right_cancel (hx'.symm.trans hy')
    have hcard := Finset.card_le_card_of_injOn f hmap hinj
    simpa only [Finset.card_erase_add_one hu] using Nat.add_le_add_right hcard 1
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hempty]

end WeakSidonBound

namespace WeakSidonDirections

variable {K : Type*} [Field K]

private theorem endpoints_ne (h₂ : (2 : K) ≠ 0) {c d : K} (hd : d ≠ 0) :
    c - d ≠ c + d := by
  intro he
  have hz : (2 : K) * d = 0 := calc
    _ = (c + d) - (c - d) := by ring
    _ = 0 := sub_eq_zero.mpr he.symm
  exact hd ((mul_eq_zero.mp hz).resolve_left h₂)

variable [Fintype K] [DecidableEq K]

/-- Nonzero directions whose two opposite endpoints around `c` are both in `S`. -/
def directions (S : Finset K) (c : K) : Finset K :=
  (Finset.univ.erase 0).filter fun d => c - d ∈ S ∧ c + d ∈ S

/-- The weak Sidon condition permits at most one unordered pair of distinct endpoints
at any center. Its two possible orientations are the only allowable directions. -/
theorem card_directions_le_two (S : Finset K) (c : K) (h₂ : (2 : K) ≠ 0)
    (hSidon : ∀ {a b e f : K}, a ∈ S → b ∈ S → e ∈ S → f ∈ S → a ≠ b → e ≠ f →
      a + b = e + f → (a = e ∧ b = f) ∨ (a = f ∧ b = e)) :
    (directions S c).card ≤ 2 := by
  obtain hempty | ⟨d₀, hd₀⟩ := Finset.eq_empty_or_nonempty (directions S c)
  · simp [hempty]
  obtain ⟨hd₀', h₀left, h₀right⟩ := Finset.mem_filter.mp hd₀
  have h₀ne : d₀ ≠ 0 := (Finset.mem_erase.mp hd₀').1
  have hsubset : directions S c ⊆ ({d₀, -d₀} : Finset K) := by
    intro d hd
    obtain ⟨hd', hleft, hright⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd').1
    have hsum : (c - d) + (c + d) = (c - d₀) + (c + d₀) := by ring
    rcases hSidon hleft hright h₀left h₀right (endpoints_ne h₂ hne) (endpoints_ne h₂ h₀ne) hsum with
      ⟨he, _⟩ | ⟨he, _⟩
    · have hneg : -d = -d₀ := add_left_cancel (by simpa only [sub_eq_add_neg] using he)
      have h : d = d₀ := neg_injective hneg
      rw [h]
      exact Finset.mem_insert_self _ _
    · have hneg : -d = d₀ := add_left_cancel (by simpa only [sub_eq_add_neg] using he)
      have h : d = -d₀ := by simpa only [neg_neg] using congrArg (fun x : K => -x) hneg
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
  calc
    _ ≤ ({d₀, -d₀} : Finset K).card := Finset.card_le_card hsubset
    _ ≤ 2 := by
      simpa only [Finset.card_singleton] using Finset.card_insert_le d₀ ({-d₀} : Finset K)

end WeakSidonDirections

open scoped BigOperators

namespace WeakSidonDoubleCount

variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

/-- Every ordered pair of distinct elements contributes to its unique nonzero difference. -/
theorem sum_differenceReps (S : Finset K) :
    (∑ d ∈ (Finset.univ : Finset K).erase 0, (S.filter fun b => b + d ∈ S).card) =
      S.card * (S.card - 1) := by
  let D := (Finset.univ : Finset K).erase 0
  change (∑ d ∈ D, (S.filter fun b => b + d ∈ S).card) = S.card * (S.card - 1)
  rw [← Finset.card_sigma]
  calc
    (D.sigma fun d => S.filter fun b => b + d ∈ S).card = S.offDiag.card := by
      refine Finset.card_nbij' (fun p => (p.2 + p.1, p.2))
        (fun p => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨d, b⟩ hp
        obtain ⟨hd, hb⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hbS, hadd⟩ := Finset.mem_filter.mp hb
        have hd0 := (Finset.mem_erase.mp hd).1
        apply Finset.mem_offDiag.mpr
        refine ⟨hadd, hbS, ?_⟩
        change b + d ≠ b
        intro he
        apply hd0
        exact add_left_cancel (show b + d = b + 0 by simpa only [add_zero] using he)
      · rintro ⟨a, b⟩ hp
        obtain ⟨haS, hbS, hab⟩ := Finset.mem_offDiag.mp hp
        apply Finset.mem_sigma.mpr
        refine ⟨?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hab, Finset.mem_univ _⟩
        · exact Finset.mem_filter.mpr ⟨hbS, by simpa [add_comm b] using haS⟩
      · rintro ⟨d, b⟩ _
        change (⟨b + d - b, b⟩ : Sigma fun _ : K => K) = ⟨d, b⟩
        rw [add_comm b d, add_sub_cancel_right]
      · rintro ⟨a, b⟩ _
        change (b + (a - b), b) = (a, b)
        rw [add_comm b, sub_add_cancel]
    _ = _ := by rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

/-- Interchange the sums over differences and over progression centers. -/
theorem sum_progressionCenters (S : Finset K) :
    (∑ d ∈ (Finset.univ : Finset K).erase 0,
      (S.filter fun c => c - d ∈ S ∧ c + d ∈ S).card) =
    ∑ c ∈ S, (((Finset.univ : Finset K).erase 0).filter
      fun d => c - d ∈ S ∧ c + d ∈ S).card := by
  let D := (Finset.univ : Finset K).erase 0
  change (∑ d ∈ D, (S.filter fun c => c - d ∈ S ∧ c + d ∈ S).card) =
    ∑ c ∈ S, (D.filter fun d => c - d ∈ S ∧ c + d ∈ S).card
  calc
    _ = ∑ d ∈ D, ∑ c ∈ S, if c - d ∈ S ∧ c + d ∈ S then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ c ∈ S, ∑ d ∈ D, if c - d ∈ S ∧ c + d ∈ S then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]

end WeakSidonDoubleCount

namespace WeakSidonBound

open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem weak_sidon_card_mul_pred_le (S : Finset K) (hs : WeakSidon S)
    (h₂ : (2 : K) ≠ 0) :
    S.card * (S.card - 1) ≤ Fintype.card K - 1 + 2 * S.card := by
  let D := (Finset.univ : Finset K).erase 0
  have hD : D.card = Fintype.card K - 1 := by simp [D]
  calc
    S.card * (S.card - 1) = ∑ d ∈ D, (starts S d).card :=
      (WeakSidonDoubleCount.sum_differenceReps S).symm
    _ ≤ ∑ d ∈ D, ((centers S d).card + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      exact card_starts_le_centers_add_one S hs (Finset.mem_erase.mp hd).1
    _ = (∑ d ∈ D, (centers S d).card) + D.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const]
      simp
    _ = (∑ c ∈ S, (WeakSidonDirections.directions S c).card) + D.card := by
      exact congrArg (· + D.card) (WeakSidonDoubleCount.sum_progressionCenters S)
    _ ≤ (∑ c ∈ S, (2 : ℕ)) + D.card := by
      apply Nat.add_le_add_right
      exact Finset.sum_le_sum fun c _ =>
        WeakSidonDirections.card_directions_le_two S c h₂ (fun {a b e f} => @hs a b e f)
    _ = Fintype.card K - 1 + 2 * S.card := by
      rw [Finset.sum_const, hD]
      simp [Nat.mul_comm, Nat.add_comm]

end WeakSidonBound
