import Mathlib

open scoped BigOperators

namespace PrimeDifferences

variable {p : ℕ} [Fact p.Prime]

def Weak (A : Finset (ZMod p)) : Prop :=
  ∀ ⦃a b c e : ZMod p⦄, a ∈ A → b ∈ A → c ∈ A → e ∈ A →
    a ≠ b → c ≠ e → a + b = c + e → (a = c ∧ b = e) ∨ (a = e ∧ b = c)

def starts (A : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) :=
  A.filter fun x => x + d ∈ A

def centers (A : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) :=
  A.filter fun c => c - d ∈ A ∧ c + d ∈ A

end PrimeDifferences

namespace PrimeDifferences

variable {p : ℕ} [Fact p.Prime]

/-- Two different directed edges with the same nonzero difference must meet. -/
theorem starts_overlap (A : Finset (ZMod p)) (hA : Weak A) {d u v : ZMod p}
    (hd : d ≠ 0) (hu : u ∈ starts A d) (hv : v ∈ starts A d) (huv : u ≠ v) :
    v = u + d ∨ v = u - d := by
  classical
  have hu' : u ∈ A ∧ u + d ∈ A := Finset.mem_filter.mp hu
  have hv' : v ∈ A ∧ v + d ∈ A := Finset.mem_filter.mp hv
  by_cases hp : v = u + d
  · exact Or.inl hp
  right
  by_contra hm
  have hcross : u ≠ v + d := by
    intro heq
    apply hm
    rw [heq]
    abel
  have hsum : u + (v + d) = (u + d) + v := by abel
  rcases hA hu'.1 hv'.2 hu'.2 hv'.1 hcross (Ne.symm hp) hsum with h | h
  · have hcancel : u + 0 = u + d := by simpa only [add_zero] using h.1
    exact hd (add_left_cancel hcancel).symm
  · exact huv h.1

/-- In characteristic at least five, a nonzero step cannot support three starts. -/
theorem starts_le_two (A : Finset (ZMod p)) (hA : Weak A) (hp : 5 ≤ p) {d : ZMod p}
    (hd : d ≠ 0) : (starts A d).card ≤ 2 := by
  classical
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 3 :=
      (CharP.cast_eq_zero_iff (ZMod p) p 3).mp (by simpa using hz)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) hdiv
    omega
  by_contra hlarge
  have hone : 1 < (starts A d).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hone
  have hadj : ∃ t, t ∈ starts A d ∧ t + d ∈ starts A d := by
    rcases starts_overlap A hA hd hu hv huv with h | h
    · exact ⟨u, hu, h ▸ hv⟩
    · have hnext : v + d = u := by rw [h]; abel
      exact ⟨v, hv, hnext.symm ▸ hu⟩
  obtain ⟨t, ht, htd⟩ := hadj
  have hsub : starts A d ⊆ ({t, t + d} : Finset (ZMod p)) := by
    intro w hw
    by_cases hw₀ : w = t
    · exact Finset.mem_insert.mpr (Or.inl hw₀)
    by_cases hw₁ : w = t + d
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hw₁))
    exfalso
    have hminus : w = t - d :=
      (starts_overlap A hA hd ht hw (Ne.symm hw₀)).resolve_left hw₁
    rcases starts_overlap A hA hd htd hw (Ne.symm hw₁) with hplus | hback
    · have hzero : (3 : ZMod p) * d = 0 := by
        linear_combination hminus - hplus
      exact (mul_ne_zero hthree hd) hzero
    · apply hw₀
      calc
        w = (t + d) - d := hback
        _ = t := by abel
  have hne : t ≠ t + d := by
    intro heq
    have hcancel : t + 0 = t + d := by simpa only [add_zero] using heq
    exact hd (add_left_cancel hcancel).symm
  have hpair : ({t, t + d} : Finset (ZMod p)).card = 2 := by simp [hne]
  exact hlarge ((Finset.card_le_card hsub).trans hpair.le)

/-- If a step has exactly two starts, its two directed edges have a center in A. -/
theorem doubled_has_center (A : Finset (ZMod p)) (hA : Weak A) {d : ZMod p}
    (hd : d ≠ 0) (hh : (starts A d).card = 2) : (centers A d).Nonempty := by
  classical
  have hone : 1 < (starts A d).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hone
  have hu' : u ∈ A ∧ u + d ∈ A := Finset.mem_filter.mp hu
  have hv' : v ∈ A ∧ v + d ∈ A := Finset.mem_filter.mp hv
  rcases starts_overlap A hA hd hu hv huv with h | h
  · have hprev : v - d = u := by rw [h]; abel
    exact ⟨v, Finset.mem_filter.mpr ⟨hv'.1, hprev.symm ▸ hu'.1, hv'.2⟩⟩
  · exact ⟨u, Finset.mem_filter.mpr ⟨hu'.1, h ▸ hv'.1, hu'.2⟩⟩

end PrimeDifferences

namespace PrimeDifferences

variable {p : ℕ} [Fact p.Prime]

/-- Each doubled difference has a center. At any one center the admissible
directions form at most one pair of opposite directions. -/
theorem doubled_le (A : Finset (ZMod p)) (hA : Weak A) (hp : 5 ≤ p) :
    (((Finset.univ : Finset (ZMod p)).erase 0).filter
      (fun d => (starts A d).card = 2)).card ≤ 2 * A.card := by
  classical
  let D := ((Finset.univ : Finset (ZMod p)).erase 0).filter
    (fun d => (starts A d).card = 2)
  let R (d c : ZMod p) := c ∈ centers A d
  have dir_ne {d : ZMod p} (hd : d ∈ D) : d ≠ 0 :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).1
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have endpoints_ne (c : ZMod p) {d : ZMod p} (hd : d ≠ 0) : c - d ≠ c + d := by
    intro h
    apply (mul_ne_zero two_ne hd)
    linear_combination -h
  have lower (d : ZMod p) (hd : d ∈ D) : 1 ≤ (A.bipartiteAbove R d).card := by
    obtain ⟨c, hc⟩ := doubled_has_center A hA (dir_ne hd) (Finset.mem_filter.mp hd).2
    exact Finset.card_pos.mpr ⟨c, (Finset.mem_bipartiteAbove R).mpr
      ⟨(Finset.mem_filter.mp hc).1, hc⟩⟩
  have upper (c : ZMod p) (_hc : c ∈ A) : (D.bipartiteBelow R c).card ≤ 2 := by
    by_cases hn : (D.bipartiteBelow R c).Nonempty
    · obtain ⟨e, he⟩ := hn
      obtain ⟨heD, heC⟩ := (Finset.mem_bipartiteBelow R).mp he
      have heEnds : c - e ∈ A ∧ c + e ∈ A := (Finset.mem_filter.mp heC).2
      have sub : D.bipartiteBelow R c ⊆ ({e, -e} : Finset (ZMod p)) := by
        intro d hd
        obtain ⟨hdD, hdC⟩ := (Finset.mem_bipartiteBelow R).mp hd
        have hdEnds : c - d ∈ A ∧ c + d ∈ A := (Finset.mem_filter.mp hdC).2
        have heq : (c - d) + (c + d) = (c - e) + (c + e) := by ring
        rcases hA hdEnds.1 hdEnds.2 heEnds.1 heEnds.2
          (endpoints_ne c (dir_ne hdD)) (endpoints_ne c (dir_ne heD)) heq with hs | hs
        · have hdEq : d = e := by linear_combination -hs.1
          simp [hdEq]
        · have hdEq : d = -e := by linear_combination -hs.1
          simp [hdEq]
      exact (Finset.card_le_card sub).trans (by
        simpa using Finset.card_insert_le e ({-e} : Finset (ZMod p)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hcount : D.card * 1 ≤ A.card * 2 := Finset.card_mul_le_card_mul R lower upper
  simpa [D, Nat.mul_comm] using hcount

end PrimeDifferences

namespace PrimeDifferences

variable {p : ℕ} [Fact p.Prime]

/-- At fixed base point, each other point of the set gives exactly one nonzero step. -/
theorem count_steps_from (A : Finset (ZMod p)) (b : ZMod p) (hb : b ∈ A) :
    (((Finset.univ : Finset (ZMod p)).erase 0).filter (fun d => b + d ∈ A)).card =
      A.card - 1 := by
  classical
  calc
    _ = (A.erase b).card := by
      apply Finset.card_nbij' (fun d => b + d) (fun y => y - b)
      · intro d hd
        obtain ⟨hd0, hbd⟩ := Finset.mem_filter.mp hd
        have hn := (Finset.mem_erase.mp hd0).1
        exact Finset.mem_erase.mpr ⟨by simpa using hn, hbd⟩
      · intro y hy
        obtain ⟨hneq, hym⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hneq,
          Finset.mem_univ _⟩, by simpa [add_comm b] using hym⟩
      · intro d _
        simp [add_comm b]
      · intro y _
        simp [add_comm b]
    _ = A.card - 1 := Finset.card_erase_of_mem hb

/-- Count all nonzero ordered differences first by their step and then by their base point. -/
theorem sum_starts (A : Finset (ZMod p)) :
    (∑ d ∈ (Finset.univ : Finset (ZMod p)).erase 0, (starts A d).card) =
      A.card * (A.card - 1) := by
  classical
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  calc
    _ = ∑ d ∈ D, ∑ b ∈ A, (if b + d ∈ A then 1 else 0 : ℕ) := by
      simp only [starts, D, Finset.sum_boole, Nat.cast_id]
    _ = ∑ b ∈ A, ∑ d ∈ D, (if b + d ∈ A then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ b ∈ A, (A.card - 1) := by
      apply Finset.sum_congr rfl
      intro b hb
      simpa only [D, Finset.sum_boole, Nat.cast_id] using count_steps_from A b hb
    _ = A.card * (A.card - 1) := by simp

/-- The extra contribution beyond one occurrence is supported on exactly the doubled steps. -/
theorem weak_sidon_bound (A : Finset (ZMod p)) (hA : Weak A) (hp : 5 ≤ p) :
    A.card * (A.card - 1) ≤ p - 1 + 2 * A.card := by
  classical
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  have hcard : D.card = p - 1 := by simp [D, ZMod.card]
  calc
    A.card * (A.card - 1) = ∑ d ∈ D, (starts A d).card := (sum_starts A).symm
    _ ≤ ∑ d ∈ D, (1 + if (starts A d).card = 2 then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h := starts_le_two A hA hp (Finset.mem_erase.mp hd).1
      split_ifs <;> omega
    _ = D.card + (D.filter (fun d => (starts A d).card = 2)).card := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
        smul_eq_mul, mul_one]
    _ ≤ p - 1 + 2 * A.card := by
      rw [hcard]
      exact Nat.add_le_add_left (doubled_le A hA hp) _

end PrimeDifferences
