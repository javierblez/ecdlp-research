import Mathlib

open scoped BigOperators

namespace EvenEnergy

variable {r : ℕ} [NeZero r]

/-- Choosing the first summand fixes the second one. -/
def rep (F : Finset (ZMod r)) (g : ZMod r) : ℕ :=
  (F.filter fun a => g - a ∈ F).card

def diag (F : Finset (ZMod r)) (g : ZMod r) : ℕ :=
  (F.filter fun a => a + a = g).card

def off : Finset (ZMod r) := Finset.univ.erase 0

def supp (F : Finset (ZMod r)) : Finset (ZMod r) :=
  (off : Finset (ZMod r)).filter fun g => 0 < rep F g

def energy (F : Finset (ZMod r)) : ℕ := ∑ g : ZMod r, (rep F g)^2

end EvenEnergy

namespace EvenEnergy

variable {r : ℕ} [NeZero r]

theorem rep_split (F : Finset (ZMod r)) (g : ZMod r) :
    ∃ k : ℕ, rep F g = diag F g + 2 * k := by
  classical
  let U := F.filter fun a => g - a ∈ F
  let D := F.filter fun a => a + a = g
  let rank := Fintype.equivFin (ZMod r)
  let L := U.filter fun a => rank a < rank (g - a)
  let R := U.filter fun a => rank (g - a) < rank a
  have inv (a : ZMod r) : g - (g - a) = a := by abel
  have fixed (a : ZMod r) : a + a = g ↔ a = g - a := by
    constructor <;> intro H <;> linear_combination H
  have flip {a : ZMod r} (ha : a ∈ U) : g - a ∈ U := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h₂, by simpa only [inv] using h₁⟩
  have diagFixed {a : ZMod r} (ha : a ∈ D) : a = g - a :=
    (fixed a).mp (Finset.mem_filter.mp ha).2
  have diagSub : D ⊆ U := by
    intro a ha
    have hF : a ∈ F := (Finset.mem_filter.mp ha).1
    exact Finset.mem_filter.mpr ⟨hF, diagFixed ha ▸ hF⟩
  have hU : U = (D ∪ L) ∪ R := by
    ext a
    constructor
    · intro ha
      rcases lt_trichotomy (rank a) (rank (g - a)) with hlt | heq | hgt
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨ha, hlt⟩))))
      · have hD : a ∈ D := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha).1, (fixed a).mpr (rank.injective heq)⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hD)))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, hgt⟩))
    · intro ha
      rcases Finset.mem_union.mp ha with h | h
      · rcases Finset.mem_union.mp h with hD | hL
        · exact diagSub hD
        · exact (Finset.mem_filter.mp hL).1
      · exact (Finset.mem_filter.mp h).1
  have hDL : Disjoint D L := by
    apply Finset.disjoint_left.mpr
    intro a ha hL
    have heq : rank a = rank (g - a) := congrArg (fun z => rank z) (diagFixed ha)
    exact (ne_of_lt (Finset.mem_filter.mp hL).2) heq
  have hDR : Disjoint (D ∪ L) R := by
    apply Finset.disjoint_left.mpr
    intro a ha hR
    have hgt : rank (g - a) < rank a := (Finset.mem_filter.mp hR).2
    rcases Finset.mem_union.mp ha with hD | hL
    · exact (ne_of_lt hgt) (congrArg (fun z => rank z) (diagFixed hD)).symm
    · exact (not_lt_of_ge hgt.le) (Finset.mem_filter.mp hL).2
  have hsame : L.card = R.card := by
    apply Finset.card_nbij' (fun a : ZMod r => g - a) (fun a : ZMod r => g - a)
    · intro a ha
      obtain ⟨hU₁, hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨flip hU₁, by simpa only [inv] using hlt⟩
    · intro a ha
      obtain ⟨hU₁, hgt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨flip hU₁, by simpa only [inv] using hgt⟩
    · intro a _
      exact inv a
    · intro a _
      exact inv a
  have hcard : U.card = D.card + L.card + R.card := by
    calc
      U.card = ((D ∪ L) ∪ R).card := congrArg Finset.card hU
      _ = D.card + L.card + R.card := by
        rw [Finset.card_union_of_disjoint hDR, Finset.card_union_of_disjoint hDL]
  refine ⟨L.card, ?_⟩
  change U.card = D.card + 2 * L.card
  omega

theorem rep_zero (F : Finset (ZMod r)) (hs : ∀ a ∈ F, -a ∈ F) : rep F 0 = F.card := by
  classical
  unfold rep
  apply congrArg Finset.card
  ext a
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).1
  · intro ha
    exact Finset.mem_filter.mpr ⟨ha, by simpa only [zero_sub] using hs a ha⟩

end EvenEnergy

namespace EvenEnergy

variable {r : ℕ} [NeZero r]

/-- Translation by a fixed summand permutes the group. Summing all row sizes
therefore counts every ordered pair of elements of `F` once. -/
theorem mass_off (F : Finset (ZMod r)) (hs : ∀ a ∈ F, -a ∈ F) :
    (∑ g ∈ (off : Finset (ZMod r)), rep F g) = F.card * (F.card - 1) := by
  classical
  let R (g a : ZMod r) := g - a ∈ F
  have size (a : ZMod r) :
      ((Finset.univ : Finset (ZMod r)).filter (fun g => g - a ∈ F)).card = F.card := by
    have hset : (Finset.univ : Finset (ZMod r)).filter (fun g => g - a ∈ F) =
        F.image (fun b => b + a) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hg
        exact ⟨g - a, hg, sub_add_cancel g a⟩
      · rintro ⟨b, hb, rfl⟩
        simpa using hb
    rw [hset]
    exact Finset.card_image_of_injective F (fun _ _ h => add_right_cancel h)
  have total : (∑ g : ZMod r, rep F g) = F.card * F.card := by
    calc
      (∑ g : ZMod r, rep F g) = ∑ a ∈ F,
          ((Finset.univ : Finset (ZMod r)).filter (fun g => g - a ∈ F)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := Finset.univ) (t := F) R
      _ = ∑ _a ∈ F, F.card := Finset.sum_congr rfl fun a _ => size a
      _ = F.card * F.card := by simp
  have split := Finset.sum_erase_add (Finset.univ : Finset (ZMod r)) (rep F) (Finset.mem_univ 0)
  rw [rep_zero F hs, total] at split
  change (∑ g ∈ (Finset.univ : Finset (ZMod r)).erase 0, rep F g) = _
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Every element contributes exactly once, in its nonzero doubling fiber. -/
theorem diag_off (F : Finset (ZMod r)) (hn : ∀ a ∈ F, a + a ≠ 0) :
    (∑ g ∈ (off : Finset (ZMod r)), diag F g) = F.card := by
  classical
  have hmap : (F : Set (ZMod r)).MapsTo (fun a => a + a) (off : Finset (ZMod r)) := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨hn a ha, Finset.mem_univ _⟩
  exact (Finset.card_eq_sum_card_fiberwise hmap).symm

end EvenEnergy

namespace EvenEnergy

variable {r : ℕ} [NeZero r]

/-- At zero the two inputs are opposite and the fiber contributes exactly the square of the set size. -/
theorem energy_split (F : Finset (ZMod r)) (hs : ∀ a ∈ F, -a ∈ F) :
    energy F = F.card ^ 2 + ∑ g ∈ (off : Finset (ZMod r)), (rep F g) ^ 2 := by
  classical
  calc
    energy F = (∑ g ∈ (off : Finset (ZMod r)), (rep F g) ^ 2) + (rep F 0) ^ 2 :=
      (Finset.sum_erase_add _ (fun g : ZMod r => (rep F g) ^ 2) (Finset.mem_univ 0)).symm
    _ = _ := by rw [rep_zero F hs, Nat.add_comm]

/-- Cauchy–Schwarz weighted by the indicator of the nonempty nonzero fibers. -/
theorem cauchy_off (F : Finset (ZMod r)) (hs : ∀ a ∈ F, -a ∈ F) :
    (F.card * (F.card - 1)) ^ 2 ≤ (supp F).card * (energy F - F.card ^ 2) := by
  classical
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (off : Finset (ZMod r))
    (r := rep F) (f := fun g => if 0 < rep F g then (1 : ℕ) else 0)
    (g := fun g => (rep F g) ^ 2)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (by
      intro g _
      by_cases hg : 0 < rep F g
      · simp [hg]
      · have hz : rep F g = 0 := by omega
        simp [hz])
  have hind :
      (∑ g ∈ (off : Finset (ZMod r)), if 0 < rep F g then (1 : ℕ) else 0) =
        (supp F).card := by simp only [supp, Finset.sum_boole, Nat.cast_id]
  have henergy : energy F - F.card ^ 2 =
      ∑ g ∈ (off : Finset (ZMod r)), (rep F g) ^ 2 := by
    rw [energy_split F hs, Nat.add_sub_cancel_left]
  rw [← mass_off F hs, henergy, ← hind]
  exact hc

end EvenEnergy

namespace EvenEnergy

variable {r : ℕ} [NeZero r]

private def lit (n : ℕ) : ℕ := if 0 < n then 1 else 0

private theorem mass_id (n : ℕ) : n * (n - 1) + n = n^2 := by
  cases n with
  | zero => decide
  | succ n => rw [Nat.succ_sub_one]; simp only [Nat.succ_eq_add_one]; ring

/-- Two ordered representations, counting a diagonal twice, pay for an occupied fiber. -/
private theorem orbit_min (n h k : ℕ) (hk : n = h + 2*k) : 2*lit n ≤ n+h := by
  unfold lit
  split_ifs <;> omega

/-- The weaker gap holds for every representation count, even with repeated diagonals. -/
private theorem local_gap (n : ℕ) : 3*n ≤ n^2 + 2*lit n := by
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  simp only [lit, Nat.succ_pos, if_true, Nat.succ_eq_add_one]
  nlinarith [Nat.zero_le (n*n)]

private theorem unmerged (n h k : ℕ) (hk : n = h + 2*k)
    (hu : 2*lit n = n+h) : n^2 + h = 2*n := by
  unfold lit at hu
  split_ifs at hu with hp
  · have hc : n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl <;> omega
  · have hz : n = 0 := by omega
    subst n
    omega

/-- Nonzero support, energy excess, and the equivalence of the two extremal cases. -/
theorem symmetric_bounds (F : Finset (ZMod r)) (hs : ∀ a ∈ F, -a ∈ F)
    (hn : ∀ a ∈ F, a+a ≠ 0) :
    2*(supp F).card ≤ F.card^2 ∧
    3*F.card^2-3*F.card ≤ energy F ∧
    F.card^2-2*(supp F).card ≤ energy F-(3*F.card^2-3*F.card) ∧
    (2*(supp F).card = F.card^2 ↔ energy F = 3*F.card^2-3*F.card) := by
  classical
  let D := (off : Finset (ZMod r))
  have hm : (∑ g ∈ D, rep F g) + F.card = F.card^2 := by
    rw [mass_off F hs, mass_id]
  have hd : (∑ g ∈ D, diag F g) = F.card := diag_off F hn
  have he : energy F = F.card^2 + ∑ g ∈ D, (rep F g)^2 := energy_split F hs
  have hi : (∑ g ∈ D, lit (rep F g)) = (supp F).card := by
    simp only [lit, D, supp, Finset.sum_boole, Nat.cast_id]
  have hpoint (g : ZMod r) (_hg : g ∈ D) : 2*lit (rep F g) ≤ rep F g + diag F g := by
    obtain ⟨k,hk⟩ := rep_split F g
    exact orbit_min _ _ k hk
  have htot := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hi, hd] at htot
  have hcap : 2*(supp F).card ≤ F.card^2 := by omega
  have hoff := Finset.sum_le_sum (s := D) (fun g _ => local_gap (rep F g))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hi] at hoff
  refine ⟨hcap, by omega, by omega, ?_⟩
  constructor
  · intro hmax
    have hexact : (∑ g ∈ D, 2*lit (rep F g)) = ∑ g ∈ D, (rep F g + diag F g) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hi, hd]
      omega
    have hf (g : ZMod r) (hg : g ∈ D) : 2*lit (rep F g) = rep F g + diag F g := by
      by_contra hne
      have hlt := lt_of_le_of_ne (hpoint g hg) hne
      have hbad := Finset.sum_lt_sum hpoint ⟨g, hg, hlt⟩
      exact (ne_of_lt hbad) hexact
    have hsum : (∑ g ∈ D, ((rep F g)^2 + diag F g)) = ∑ g ∈ D, 2*rep F g := by
      apply Finset.sum_congr rfl
      intro g hg
      obtain ⟨k,hk⟩ := rep_split F g
      exact unmerged _ _ k hk (hf g hg)
    rw [Finset.sum_add_distrib, hd, ← Finset.mul_sum] at hsum
    omega
  · intro hmin
    omega

end EvenEnergy
