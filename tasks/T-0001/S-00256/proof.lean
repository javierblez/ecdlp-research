import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace SymmetricEnergy

variable {r : ℕ}

def reps (s : Finset (ZMod r)) (x : ZMod r) : ℕ :=
  ((s.product s).filter fun p => p.1 + p.2 = x).card

def diagonal (s : Finset (ZMod r)) (x : ZMod r) : ℕ :=
  (s.filter fun a => a + a = x).card

def ascending (s : Finset (ZMod r)) (x : ZMod r) : ℕ :=
  ((s.product s).filter fun p => p.1.val < p.2.val ∧ p.1 + p.2 = x).card

/-- Coordinate reversal pairs the ascending and descending off-diagonal representations. -/
theorem reps_decomp [NeZero r] (s : Finset (ZMod r)) (x : ZMod r) :
    reps s x = diagonal s x + 2 * ascending s x := by
  let T := s.product s
  let D := T.filter fun p => p.1 = p.2 ∧ p.1 + p.2 = x
  let A := T.filter fun p => p.1.val < p.2.val ∧ p.1 + p.2 = x
  let B := T.filter fun p => p.2.val < p.1.val ∧ p.1 + p.2 = x
  have hcover : T.filter (fun p => p.1 + p.2 = x) = D ∪ (A ∪ B) := by
    ext p
    simp only [D, A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, he⟩
      rcases lt_trichotomy p.1.val p.2.val with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hp, hlt, he⟩)
      · exact Or.inl ⟨hp, ZMod.val_injective r heq, he⟩
      · exact Or.inr (Or.inr ⟨hp, hgt, he⟩)
    · rintro (⟨hp, _, he⟩ | (⟨hp, _, he⟩ | ⟨hp, _, he⟩)) <;> exact ⟨hp, he⟩
  have hDAB : Disjoint D (A ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    have he := congrArg ZMod.val (Finset.mem_filter.mp hp).2.1
    rcases Finset.mem_union.mp h with h | h
    · exact (ne_of_lt (Finset.mem_filter.mp h).2.1) he
    · exact (ne_of_lt (Finset.mem_filter.mp h).2.1) he.symm
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (lt_asymm (Finset.mem_filter.mp hp).2.1) (Finset.mem_filter.mp hq).2.1
  have hDcard : D.card = diagonal s x := by
    unfold diagonal
    refine Finset.card_bij' (fun p _ => p.1) (fun a _ => (a, a)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, heq, heval⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, by simpa only [← heq] using heval⟩
    · intro a ha
      obtain ⟨hmem, heval⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem, hmem⟩, rfl, heval⟩
    · intro p hp
      exact Prod.ext rfl (Finset.mem_filter.mp hp).2.1
    · intro a _
      rfl
  have hABcard : A.card = B.card := by
    refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hlt, heval⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, hlt, by simpa [add_comm] using heval⟩
    · intro p hp
      obtain ⟨hmem, hlt, heval⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, hlt, by simpa [add_comm] using heval⟩
    · intro p _
      rfl
    · intro p _
      rfl
  change (T.filter fun p => p.1 + p.2 = x).card = diagonal s x + 2 * A.card
  rw [hcover, Finset.card_union_of_disjoint hDAB, Finset.card_union_of_disjoint hAB,
    hDcard, ← hABcard, Nat.two_mul]

/-- Over odd modulus doubling is multiplication by a unit. -/
theorem diagonal_le_one (hr : Odd r) (s : Finset (ZMod r)) (x : ZMod r) :
    diagonal s x ≤ 1 := by
  unfold diagonal
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have hunit : IsUnit (2 : ZMod r) := by
    simpa using (ZMod.isUnit_iff_coprime 2 r).mpr hr.coprime_two_left
  apply hunit.mul_left_cancel
  rw [two_mul, two_mul, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

variable {r : ℕ} [NeZero r]

def offZero (r : ℕ) [NeZero r] : Finset (ZMod r) := Finset.univ.erase 0

omit [NeZero r] in
theorem reps_zero (s : Finset (ZMod r)) (hs : ∀ a ∈ s, -a ∈ s) :
    reps s 0 = s.card := by
  let e : ZMod r ↪ ZMod r × ZMod r :=
    ⟨fun a => (a, -a), fun _ _ h => congrArg Prod.fst h⟩
  have he : (s.product s).filter (fun p => p.1 + p.2 = 0) = s.map e := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hzero⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, _⟩ := Finset.mem_product.mp hp
      exact Finset.mem_map.mpr ⟨p.1, ha,
        Prod.ext rfl (eq_neg_of_add_eq_zero_right hzero).symm⟩
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hs a ha⟩, add_neg_cancel a⟩
  rw [reps, he, Finset.card_map]

theorem sum_reps_offZero (s : Finset (ZMod r)) (hs : ∀ a ∈ s, -a ∈ s) :
    (∑ x ∈ offZero r, reps s x) = s.card * (s.card - 1) := by
  rw [show (∑ x ∈ offZero r, reps s x) =
      ((s.product s).filter (fun p => ¬ p.1 + p.2 = 0)).card from by
    unfold reps
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [offZero]]
  have hcount := Finset.card_filter_add_card_filter_not (s := s.product s)
    (fun p => p.1 + p.2 = 0)
  change reps s 0 + ((s.product s).filter (fun p => ¬ p.1 + p.2 = 0)).card =
    (s.product s).card at hcount
  have hprod : (s.product s).card = s.card * s.card := Finset.card_product s s
  rw [reps_zero s hs, hprod] at hcount
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem sum_diag_offZero (hr : Odd r) (s : Finset (ZMod r)) (hno : 0 ∉ s) :
    (∑ x ∈ offZero r, diagonal s x) = s.card := by
  unfold diagonal
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro a ha
  simp only [offZero, Finset.mem_erase, Finset.mem_univ, and_true]
  exact fun h => hno ((ZMod.add_self_eq_zero_iff_eq_zero hr).mp h ▸ ha)

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

private theorem sum_eq_of_le_iff {I : Type*} (t : Finset I) (f g : I → ℕ)
    (h : ∀ i ∈ t, f i ≤ g i) :
    (∑ i ∈ t, f i) = (∑ i ∈ t, g i) ↔ ∀ i ∈ t, f i = g i := by
  constructor
  · intro he i hi
    by_contra hn
    exact (ne_of_lt (Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) hn⟩)) he
  · exact Finset.sum_congr rfl

private theorem orbit_energy (d u : ℕ) (hd : d ≤ 1) :
    d + 4 * u ≤ (d + 2 * u) ^ 2 ∧
      ((d + 2 * u) ^ 2 = d + 4 * u ↔ d + u ≤ 1) := by
  have hd_sq : d * d = d := by
    have h : d = 0 ∨ d = 1 := by omega
    rcases h with rfl | rfl <;> simp
  by_cases hu : u = 0
  · subst u
    simp [pow_two, hd_sq, hd]
  have hv : 1 ≤ d + u := by omega
  have hm := congrArg (fun z : ℕ => 4 * u * z) (Nat.sub_add_cancel hv)
  have hexp : (d + 2 * u) ^ 2 = d + 4 * u + 4 * u * (d + u - 1) := by
    nlinarith [hd_sq, hm]
  rw [hexp]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  constructor
  · intro he
    have hprod : 4 * u * (d + u - 1) = 0 := by omega
    have hleft : 4 * u ≠ 0 := mul_ne_zero (by decide) hu
    have hz := (mul_eq_zero.mp hprod).resolve_left hleft
    omega
  · intro h
    have hz : d + u - 1 = 0 := by omega
    simp [hz]

private theorem orbit_coverage (d u : ℕ) :
    (if d + 2 * u ≠ 0 then 1 else 0) ≤ d + u ∧
      ((if d + 2 * u ≠ 0 then 1 else 0) = d + u ↔ d + u ≤ 1) := by
  by_cases h : d + 2 * u ≠ 0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- Compare the independent-orbit totals to the energy and support after grouping equal sums. -/
theorem orbit_totals {I : Type*} (t : Finset I) (d u : I → ℕ) (hd : ∀ x ∈ t, d x ≤ 1) :
    let w := fun x : I => d x + 2 * u x
    let support := t.filter (fun x => w x ≠ 0)
    (∑ x ∈ t, (d x + 4 * u x)) ≤ (∑ x ∈ t, (w x)^2) ∧
    support.card ≤ (∑ x ∈ t, (d x + u x)) ∧
    ((support.card = (∑ x ∈ t, (d x + u x))) ↔
      (∑ x ∈ t, (w x)^2) = (∑ x ∈ t, (d x + 4 * u x))) := by
  let w := fun x => d x + 2 * u x
  have henergy : ∀ x ∈ t, d x + 4 * u x ≤ (w x)^2 :=
    fun x hx => (orbit_energy (d x) (u x) (hd x hx)).1
  have hcover : ∀ x ∈ t, (if w x ≠ 0 then 1 else 0) ≤ d x + u x :=
    fun x _ => (orbit_coverage (d x) (u x)).1
  have hcard : (∑ x ∈ t, if w x ≠ 0 then (1 : ℕ) else 0) =
      (t.filter (fun x => w x ≠ 0)).card := by
    rw [← Finset.sum_filter]
    simp
  have hcap : (t.filter (fun x => w x ≠ 0)).card ≤ ∑ x ∈ t, (d x + u x) := by
    rw [← hcard]
    exact Finset.sum_le_sum hcover
  have hequiv : ((t.filter (fun x => w x ≠ 0)).card = ∑ x ∈ t, (d x + u x)) ↔
      (∑ x ∈ t, (w x)^2) = ∑ x ∈ t, (d x + 4 * u x) := by
    rw [← hcard, sum_eq_of_le_iff t _ _ hcover]
    constructor
    · intro h
      apply Eq.symm
      apply (sum_eq_of_le_iff t _ _ henergy).mpr
      intro x hx
      exact ((orbit_energy (d x) (u x) (hd x hx)).2.mpr
        ((orbit_coverage (d x) (u x)).2.mp (h x hx))).symm
    · intro h x hx
      have he := (sum_eq_of_le_iff t _ _ henergy).mp h.symm x hx
      exact (orbit_coverage (d x) (u x)).2.mpr
        ((orbit_energy (d x) (u x) (hd x hx)).2.mp he.symm)
  exact ⟨Finset.sum_le_sum henergy, hcap, hequiv⟩

/-- Cauchy-Schwarz for a sequence whose zero entries are omitted from its support. -/
theorem support_cauchy_schwarz {I : Type*} (t : Finset I) (w : I → ℕ) :
    (∑ x ∈ t, w x)^2 ≤ (t.filter (fun x => w x ≠ 0)).card * ∑ x ∈ t, (w x)^2 := by
  let support := t.filter (fun x => w x ≠ 0)
  have hsum : (∑ x ∈ support, w x) = ∑ x ∈ t, w x := by
    rw [show support = t.filter (fun x => w x ≠ 0) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : w x = 0 <;> simp [h]
  have hsquares : (∑ x ∈ support, (w x)^2) = ∑ x ∈ t, (w x)^2 := by
    rw [show support = t.filter (fun x => w x ≠ 0) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : w x = 0 <;> simp [h]
  simpa [hsum, hsquares] using (Finset.sum_mul_sq_le_sq_mul_sq support (fun _ => (1 : ℕ)) w)

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

variable {r : ℕ} [NeZero r]

/-- The sum of the squares of all ordered representation counts. -/
def energy (s : Finset (ZMod r)) : ℕ := ∑ x : ZMod r, (reps s x)^2

/-- The support of the nonzero representation counts. -/
def nonzeroSumset (s : Finset (ZMod r)) : Finset (ZMod r) :=
  (offZero r).filter (fun x => reps s x ≠ 0)

theorem mem_nonzeroSumset_iff (s : Finset (ZMod r)) (x : ZMod r) :
    x ∈ nonzeroSumset s ↔ x ≠ 0 ∧ ∃ a ∈ s, ∃ b ∈ s, a + b = x := by
  constructor
  · intro hx
    obtain ⟨hx0, hcount⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcount)
    obtain ⟨hp0, hsum⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp0
    exact ⟨(Finset.mem_erase.mp hx0).1, p.1, ha, p.2, hb, hsum⟩
  · rintro ⟨hx, a, ha, b, hb, hab⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨(a,b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hab⟩⟩)

/-- Negation symmetry gives exactly the square of the set size in the zero fiber. -/
theorem energy_split (s : Finset (ZMod r)) (hs : ∀ a ∈ s, -a ∈ s) :
    energy s = s.card ^ 2 + ∑ x ∈ offZero r, (reps s x)^2 := by
  calc
    energy s = (∑ x ∈ offZero r, (reps s x)^2) + (reps s 0)^2 := by
      symm
      exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
    _ = _ := by rw [reps_zero s hs, add_comm]

/-- Cauchy-Schwarz for the off-zero fibers, summing only on the support. -/
theorem coverage_cauchy_schwarz (s : Finset (ZMod r)) (hs : ∀ a ∈ s, -a ∈ s) :
    (s.card * (s.card - 1))^2 ≤ (nonzeroSumset s).card * (energy s - s.card^2) := by
  have hsub : energy s - s.card^2 = ∑ x ∈ offZero r, (reps s x)^2 := by
    rw [energy_split s hs]
    omega
  rw [hsub, ← sum_reps_offZero s hs]
  exact support_cauchy_schwarz (offZero r) (reps s)

/-- The sharp counting estimates and their equivalent equality cases. -/
theorem energy_and_coverage (hr : Odd r) (s : Finset (ZMod r))
    (hs : ∀ a ∈ s, -a ∈ s) (hno : 0 ∉ s) :
    3 * s.card^2 - 3 * s.card ≤ energy s ∧
      2 * (nonzeroSumset s).card ≤ s.card^2 ∧
      (2 * (nonzeroSumset s).card = s.card^2 ↔ energy s = 3 * s.card^2 - 3 * s.card) := by
  let t := offZero r
  let B := s.card
  let U := ∑ x ∈ t, ascending s x
  have hd : (∑ x ∈ t, diagonal s x) = B := sum_diag_offZero hr s hno
  have hm : (∑ x ∈ t, reps s x) + B = B^2 := by
    change (∑ x ∈ offZero r, reps s x) + s.card = s.card^2
    rw [sum_reps_offZero s hs, Nat.mul_sub_one, pow_two, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hu : (∑ x ∈ t, reps s x) = B + 2 * U := by
    simp_rw [reps_decomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have hcount : 2 * (B + U) = B^2 := by omega
  have hfloor : (∑ x ∈ t, (diagonal s x + 4 * ascending s x)) = B + 4 * U := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have horbits : (∑ x ∈ t, (diagonal s x + ascending s x)) = B + U := by
    rw [Finset.sum_add_distrib, hd]
  have ht := orbit_totals t (diagonal s) (ascending s) (fun x _ => diagonal_le_one hr s x)
  simp only [← reps_decomp] at ht
  rw [hfloor, horbits] at ht
  change B + 4 * U ≤ (∑ x ∈ t, (reps s x)^2) ∧
    (nonzeroSumset s).card ≤ B + U ∧
    ((nonzeroSumset s).card = B + U ↔ (∑ x ∈ t, (reps s x)^2) = B + 4 * U) at ht
  rcases ht with ⟨hElower, hSlower, hEq⟩
  have hE : energy s = B^2 + ∑ x ∈ t, (reps s x)^2 := energy_split s hs
  have hB : 3 * B^2 - 3 * B = B^2 + B + 4 * U := by omega
  change 3 * B^2 - 3 * B ≤ energy s ∧
    2 * (nonzeroSumset s).card ≤ B^2 ∧
    (2 * (nonzeroSumset s).card = B^2 ↔ energy s = 3 * B^2 - 3 * B)
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro h
    have he := hEq.mp (by omega)
    omega
  · intro h
    have he := hEq.mpr (by omega)
    omega

end SymmetricEnergy


namespace SymmetricEnergy

/-- Quantitative fiber gap for any number of diagonal representations. -/
theorem general_local_gap (d u : ℕ) :
    d + 4 * u + 2 * (d + u - (if d + 2 * u ≠ 0 then 1 else 0)) ≤ (d + 2 * u) ^ 2 := by
  cases u with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      simp
      have hd := Nat.le_mul_self d
      nlinarith
  | succ u =>
    rw [ite_eq_left (show d + 2 * (u + 1) ≠ 0 by omega),
      show d + (u + 1) - 1 = d + u by omega]
    nlinarith [Nat.zero_le (d * d), Nat.zero_le (d * u), Nat.zero_le (u * u)]

/-- The orbit-energy bound is tight precisely when a fiber has at most one orbit. -/
theorem general_orbit_energy (d u : ℕ) :
    d + 4 * u ≤ (d + 2 * u) ^ 2 ∧ ((d + 2 * u) ^ 2 = d + 4 * u ↔ d + u ≤ 1) := by
  have hg := general_local_gap d u
  refine ⟨le_trans (Nat.le_add_right _ _) hg, ?_⟩
  constructor
  · intro he
    rw [he] at hg
    by_cases hw : d + 2 * u = 0
    · omega
    · simp only [ite_eq_left hw] at hg
      omega
  · intro h
    have hcases : (d = 0 ∧ u = 0) ∨ (d = 1 ∧ u = 0) ∨ (d = 0 ∧ u = 1) := by
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end SymmetricEnergy

namespace SymmetricEnergy

open scoped BigOperators

/-- Compare independent-orbit totals without limiting diagonal multiplicities. -/
theorem orbit_totals_general {I : Type*} (t : Finset I) (d u : I → ℕ) :
    let w := fun x : I => d x + 2 * u x
    let support := t.filter (fun x => w x ≠ 0)
    (∑ x ∈ t, (d x + 4 * u x)) ≤ (∑ x ∈ t, (w x)^2) ∧
    support.card ≤ (∑ x ∈ t, (d x + u x)) ∧
    ((support.card = (∑ x ∈ t, (d x + u x))) ↔
      (∑ x ∈ t, (w x)^2) = (∑ x ∈ t, (d x + 4 * u x))) := by
  let w := fun x => d x + 2 * u x
  have henergy : ∀ x ∈ t, d x + 4 * u x ≤ (w x)^2 :=
    fun x _ => (general_orbit_energy (d x) (u x)).1
  have hcover : ∀ x ∈ t, (if w x ≠ 0 then 1 else 0) ≤ d x + u x :=
    fun x _ => (orbit_coverage (d x) (u x)).1
  have hcard : (∑ x ∈ t, if w x ≠ 0 then (1 : ℕ) else 0) =
      (t.filter (fun x => w x ≠ 0)).card := by
    rw [← Finset.sum_filter]
    simp
  have hcap : (t.filter (fun x => w x ≠ 0)).card ≤ ∑ x ∈ t, (d x + u x) := by
    rw [← hcard]
    exact Finset.sum_le_sum hcover
  have hequiv : ((t.filter (fun x => w x ≠ 0)).card = ∑ x ∈ t, (d x + u x)) ↔
      (∑ x ∈ t, (w x)^2) = ∑ x ∈ t, (d x + 4 * u x) := by
    rw [← hcard, sum_eq_of_le_iff t _ _ hcover]
    constructor
    · intro h
      apply Eq.symm
      apply (sum_eq_of_le_iff t _ _ henergy).mpr
      intro x hx
      exact ((general_orbit_energy (d x) (u x)).2.mpr
        ((orbit_coverage (d x) (u x)).2.mp (h x hx))).symm
    · intro h x hx
      have he := (sum_eq_of_le_iff t _ _ henergy).mp h.symm x hx
      exact (orbit_coverage (d x) (u x)).2.mpr
        ((general_orbit_energy (d x) (u x)).2.mp he.symm)
  exact ⟨Finset.sum_le_sum henergy, hcap, hequiv⟩

variable {r : ℕ} [NeZero r]

/-- If no diagonal representation sums to zero, every element contributes off zero. -/
theorem sum_diag_offZero_general (s : Finset (ZMod r)) (hno : ∀ a ∈ s, a + a ≠ 0) :
    (∑ x ∈ offZero r, diagonal s x) = s.card := by
  unfold diagonal
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro a ha
  simp only [offZero, Finset.mem_erase, Finset.mem_univ, and_true]
  exact hno a ha

/-- Energy, coverage, and their equivalent equality cases without an oddness assumption. -/
theorem energy_and_coverage_general (s : Finset (ZMod r))
    (hs : ∀ a ∈ s, -a ∈ s) (hno : ∀ a ∈ s, a + a ≠ 0) :
    3 * s.card^2 - 3 * s.card ≤ energy s ∧
      2 * (nonzeroSumset s).card ≤ s.card^2 ∧
      (2 * (nonzeroSumset s).card = s.card^2 ↔ energy s = 3 * s.card^2 - 3 * s.card) := by
  let t := offZero r
  let B := s.card
  let U := ∑ x ∈ t, ascending s x
  have hd : (∑ x ∈ t, diagonal s x) = B := sum_diag_offZero_general s hno
  have hm : (∑ x ∈ t, reps s x) + B = B^2 := by
    change (∑ x ∈ offZero r, reps s x) + s.card = s.card^2
    rw [sum_reps_offZero s hs, Nat.mul_sub_one, pow_two, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hu : (∑ x ∈ t, reps s x) = B + 2 * U := by
    simp_rw [reps_decomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have hcount : 2 * (B + U) = B^2 := by omega
  have hfloor : (∑ x ∈ t, (diagonal s x + 4 * ascending s x)) = B + 4 * U := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have horbits : (∑ x ∈ t, (diagonal s x + ascending s x)) = B + U := by
    rw [Finset.sum_add_distrib, hd]
  have ht := orbit_totals_general t (diagonal s) (ascending s)
  simp only [← reps_decomp] at ht
  rw [hfloor, horbits] at ht
  change B + 4 * U ≤ (∑ x ∈ t, (reps s x)^2) ∧
    (nonzeroSumset s).card ≤ B + U ∧
    ((nonzeroSumset s).card = B + U ↔ (∑ x ∈ t, (reps s x)^2) = B + 4 * U) at ht
  rcases ht with ⟨hElower, hSlower, hEq⟩
  have hE : energy s = B^2 + ∑ x ∈ t, (reps s x)^2 := energy_split s hs
  have hB : 3 * B^2 - 3 * B = B^2 + B + 4 * U := by omega
  change 3 * B^2 - 3 * B ≤ energy s ∧
    2 * (nonzeroSumset s).card ≤ B^2 ∧
    (2 * (nonzeroSumset s).card = B^2 ↔ energy s = 3 * B^2 - 3 * B)
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro h
    have he := hEq.mp (by omega)
    omega
  · intro h
    have he := hEq.mpr (by omega)
    omega

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

/-- Each additional swap orbit sharing an occupied nonzero fiber contributes at least two
units of excess energy. -/
theorem energy_gap_general {r : ℕ} [NeZero r] (s : Finset (ZMod r))
    (hs : ∀ a ∈ s, -a ∈ s) (hno : ∀ a ∈ s, a + a ≠ 0) :
    s.card^2 - 2 * (nonzeroSumset s).card ≤ energy s - (3 * s.card^2 - 3 * s.card) := by
  let t := offZero r
  let B := s.card
  let U := ∑ x ∈ t, ascending s x
  let indicator (x : ZMod r) : ℕ := if reps s x ≠ 0 then 1 else 0
  let deficit (x : ZMod r) := diagonal s x + ascending s x - indicator x
  let loss := ∑ x ∈ t, deficit x
  have hd : (∑ x ∈ t, diagonal s x) = B := sum_diag_offZero_general s hno
  have hm : (∑ x ∈ t, reps s x) + B = B^2 := by
    change (∑ x ∈ offZero r, reps s x) + s.card = s.card^2
    rw [sum_reps_offZero s hs, Nat.mul_sub_one, pow_two, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hu : (∑ x ∈ t, reps s x) = B + 2 * U := by
    simp_rw [reps_decomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have hCard : (∑ x ∈ t, indicator x) = (nonzeroSumset s).card := by
    unfold indicator nonzeroSumset t
    rw [← Finset.sum_filter]
    simp
  have hind_le (x : ZMod r) : indicator x ≤ diagonal s x + ascending s x := by
    unfold indicator
    rw [reps_decomp]
    by_cases h : diagonal s x + 2 * ascending s x ≠ 0
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hLoss : loss + (nonzeroSumset s).card = B + U := by
    rw [← hCard, show loss = (∑ x ∈ t, deficit x) from rfl, ← Finset.sum_add_distrib]
    calc
      (∑ x ∈ t, (deficit x + indicator x)) = ∑ x ∈ t, (diagonal s x + ascending s x) :=
        Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hind_le x))
      _ = B + U := by rw [Finset.sum_add_distrib, hd]
  have hsum : B + 4 * U + 2 * loss ≤ ∑ x ∈ t, (reps s x)^2 := by
    calc
      B + 4 * U + 2 * loss = ∑ x ∈ t, (diagonal s x + 4 * ascending s x + 2 * deficit x) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, U, loss]
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
        simpa [deficit, indicator, reps_decomp] using
          (general_local_gap (diagonal s x) (ascending s x))
  have he : energy s = B^2 + ∑ x ∈ t, (reps s x)^2 := energy_split s hs
  change B^2 - 2 * (nonzeroSumset s).card ≤ energy s - (3 * B^2 - 3 * B)
  omega

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

variable {r : ℕ} [NeZero r]

/-- The zero-fiber index and the subset of self-inverse inputs need not coincide. -/
def zeroIndex (s : Finset (ZMod r)) : Finset (ZMod r) := s.filter fun a => -a ∈ s

def selfInverse (s : Finset (ZMod r)) : Finset (ZMod r) := s.filter fun a => a + a = 0

omit [NeZero r] in
theorem reps_zero_arbitrary (s : Finset (ZMod r)) : reps s 0 = (zeroIndex s).card := by
  let e : ZMod r ↪ ZMod r × ZMod r :=
    ⟨fun a => (a, -a), fun _ _ h => congrArg Prod.fst h⟩
  have he : (s.product s).filter (fun p => p.1 + p.2 = 0) = (zeroIndex s).map e := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hzero⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      have hneg : p.2 = -p.1 := eq_neg_of_add_eq_zero_right hzero
      have ha' : p.1 ∈ zeroIndex s := Finset.mem_filter.mpr ⟨ha, hneg ▸ hb⟩
      exact Finset.mem_map.mpr ⟨p.1, ha', Prod.ext rfl hneg.symm⟩
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨ha, hneg⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hneg⟩, add_neg_cancel a⟩
  rw [reps, he, Finset.card_map]

theorem sum_reps_offZero_arbitrary (s : Finset (ZMod r)) :
    (∑ x ∈ offZero r, reps s x) + (zeroIndex s).card = s.card^2 := by
  rw [show (∑ x ∈ offZero r, reps s x) =
      ((s.product s).filter (fun p => ¬ p.1 + p.2 = 0)).card from by
    unfold reps
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [offZero]]
  have hcount := Finset.card_filter_add_card_filter_not (s := s.product s)
    (fun p => p.1 + p.2 = 0)
  change reps s 0 + ((s.product s).filter (fun p => ¬ p.1 + p.2 = 0)).card =
    (s.product s).card at hcount
  have hprod : (s.product s).card = s.card * s.card := Finset.card_product s s
  rw [reps_zero_arbitrary, hprod] at hcount
  simpa only [add_comm, pow_two] using hcount

theorem sum_diag_offZero_arbitrary (s : Finset (ZMod r)) :
    (∑ x ∈ offZero r, diagonal s x) + (selfInverse s).card = s.card := by
  unfold diagonal
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [offZero, Finset.mem_erase, Finset.mem_univ, and_true, selfInverse]
  exact (add_comm _ _).trans (Finset.card_filter_add_card_filter_not (s := s) (fun a => a + a = 0))

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

/-- Exact energy and coverage bounds, including the zero and diagonal corrections for a
finite subset with no symmetry assumption. -/
theorem arbitrary_energy_bounds {r : ℕ} [NeZero r] (s : Finset (ZMod r)) :
    let B := s.card
    let Z := (zeroIndex s).card
    let H := (selfInverse s).card
    let M := B^2 - Z
    let D := B - H
    Z^2 + 2 * M - D ≤ energy s ∧
      2 * (nonzeroSumset s).card ≤ M + D ∧
      (2 * (nonzeroSumset s).card = M + D ↔ energy s = Z^2 + 2 * M - D) ∧
      M + D - 2 * (nonzeroSumset s).card ≤ energy s - (Z^2 + 2 * M - D) := by
  let t := offZero r
  let B := s.card
  let Z := (zeroIndex s).card
  let H := (selfInverse s).card
  let M := B^2 - Z
  let D := B - H
  let U := ∑ x ∈ t, ascending s x
  let indicator (x : ZMod r) : ℕ := if reps s x ≠ 0 then 1 else 0
  let deficit (x : ZMod r) := diagonal s x + ascending s x - indicator x
  let loss := ∑ x ∈ t, deficit x
  have hsumM : (∑ x ∈ t, reps s x) + Z = B^2 := sum_reps_offZero_arbitrary s
  have hsumD : (∑ x ∈ t, diagonal s x) + H = B := sum_diag_offZero_arbitrary s
  have hd : (∑ x ∈ t, diagonal s x) = D := by omega
  have hm : (∑ x ∈ t, reps s x) = M := by omega
  have hu : (∑ x ∈ t, reps s x) = D + 2 * U := by
    simp_rw [reps_decomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have hfloor : (∑ x ∈ t, (diagonal s x + 4 * ascending s x)) = D + 4 * U := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have horbits : (∑ x ∈ t, (diagonal s x + ascending s x)) = D + U := by
    rw [Finset.sum_add_distrib, hd]
  have ht := orbit_totals_general t (diagonal s) (ascending s)
  simp only [← reps_decomp] at ht
  rw [hfloor, horbits] at ht
  change D + 4 * U ≤ (∑ x ∈ t, (reps s x)^2) ∧
    (nonzeroSumset s).card ≤ D + U ∧
    ((nonzeroSumset s).card = D + U ↔ (∑ x ∈ t, (reps s x)^2) = D + 4 * U) at ht
  rcases ht with ⟨hElower, hSlower, hEq⟩
  have hE : energy s = Z^2 + ∑ x ∈ t, (reps s x)^2 := by
    simpa [energy, t, Z, offZero, reps_zero_arbitrary] using
      (Finset.add_sum_erase (Finset.univ : Finset (ZMod r)) (fun x => (reps s x)^2)
        (Finset.mem_univ (0 : ZMod r))).symm
  have hCard : (∑ x ∈ t, indicator x) = (nonzeroSumset s).card := by
    unfold indicator nonzeroSumset t
    rw [← Finset.sum_filter]
    simp
  have hind_le (x : ZMod r) : indicator x ≤ diagonal s x + ascending s x := by
    unfold indicator
    rw [reps_decomp]
    by_cases h : diagonal s x + 2 * ascending s x ≠ 0
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hLoss : loss + (nonzeroSumset s).card = D + U := by
    rw [← hCard, show loss = (∑ x ∈ t, deficit x) from rfl, ← Finset.sum_add_distrib]
    calc
      (∑ x ∈ t, (deficit x + indicator x)) = ∑ x ∈ t, (diagonal s x + ascending s x) :=
        Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hind_le x))
      _ = D + U := horbits
  have hgap : D + 4 * U + 2 * loss ≤ ∑ x ∈ t, (reps s x)^2 := by
    calc
      D + 4 * U + 2 * loss = ∑ x ∈ t, (diagonal s x + 4 * ascending s x + 2 * deficit x) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, U, loss]
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
        simpa [deficit, indicator, reps_decomp] using (general_local_gap (diagonal s x) (ascending s x))
  have hbase : Z^2 + 2 * M - D = Z^2 + D + 4 * U := by omega
  change Z^2 + 2 * M - D ≤ energy s ∧
      2 * (nonzeroSumset s).card ≤ M + D ∧
      (2 * (nonzeroSumset s).card = M + D ↔ energy s = Z^2 + 2 * M - D) ∧
      M + D - 2 * (nonzeroSumset s).card ≤ energy s - (Z^2 + 2 * M - D)
  refine ⟨by omega, by omega, ?_, by omega⟩
  constructor
  · intro h
    have he := hEq.mp (by omega)
    omega
  · intro h
    have hS := hEq.mpr (by omega)
    omega

end SymmetricEnergy


namespace SymmetricEnergy

open scoped BigOperators

private theorem local_upper (B d u : ℕ) (hB : d + 2*u ≤ B) :
    (d+2*u)^2 ≤ d + 4*u + 2*B * (d+u - (if d+2*u ≠ 0 then 1 else 0)) := by
  by_cases hv : d + u = 0
  · have hd : d = 0 := by omega
    have hu : u = 0 := by omega
    simp [hd, hu]
  have hv' : 1 ≤ d+u := by omega
  have hw : 1 ≤ d+2*u := by omega
  rw [ite_eq_left (show d+2*u ≠ 0 by omega)]
  have hm := congrArg (fun z : ℕ => 2*(d+2*u)*z) (Nat.sub_add_cancel hv')
  have hn := congrArg (fun z : ℕ => d*z) (Nat.sub_add_cancel hw)
  have hbalance : d + 4*u + 2*(d+2*u)*(d+u-1) = (d+2*u)^2 + d*(d+2*u-1) := by
    nlinarith [hm, hn]
  calc
    (d+2*u)^2 ≤ (d+2*u)^2 + d*(d+2*u-1) := Nat.le_add_right _ _
    _ = d+4*u + 2*(d+2*u)*(d+u-1) := hbalance.symm
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB)) _

/-- For a fixed sum each first entry determines the second. -/
theorem reps_le_card {r : ℕ} (s : Finset (ZMod r)) (x : ZMod r) : reps s x ≤ s.card := by
  unfold reps
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext h
    rw [h] at hp'
    exact add_left_cancel (hp'.trans hq'.symm)

/-- The excess energy has both a lower and an upper bound in terms of the lost nonzero
support. This theorem gives the upper direction with constant equal to the set size. -/
theorem arbitrary_energy_gap_upper {r : ℕ} [NeZero r] (s : Finset (ZMod r)) :
    let B := s.card
    let Z := (zeroIndex s).card
    let H := (selfInverse s).card
    let M := B^2 - Z
    let D := B - H
    energy s - (Z^2 + 2*M - D) ≤ B * (M+D - 2*(nonzeroSumset s).card) := by
  let t := offZero r
  let B := s.card
  let Z := (zeroIndex s).card
  let H := (selfInverse s).card
  let M := B^2-Z
  let D := B-H
  let U := ∑ x ∈ t, ascending s x
  let indicator (x : ZMod r) : ℕ := if reps s x ≠ 0 then 1 else 0
  let deficit (x : ZMod r) := diagonal s x + ascending s x - indicator x
  let loss := ∑ x ∈ t, deficit x
  have hMass : (∑ x ∈ t, reps s x) + Z = B^2 := sum_reps_offZero_arbitrary s
  have hDiag : (∑ x ∈ t, diagonal s x) + H = B := sum_diag_offZero_arbitrary s
  have hd : (∑ x ∈ t, diagonal s x) = D := by omega
  have hm : (∑ x ∈ t, reps s x) = M := by omega
  have hu : (∑ x ∈ t, reps s x) = D + 2 * U := by
    simp_rw [reps_decomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  have hCard : (∑ x ∈ t, indicator x) = (nonzeroSumset s).card := by
    unfold indicator nonzeroSumset t
    rw [← Finset.sum_filter]
    simp
  have hind_le (x : ZMod r) : indicator x ≤ diagonal s x + ascending s x := by
    unfold indicator
    rw [reps_decomp]
    by_cases h : diagonal s x + 2*ascending s x ≠ 0
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  have hloss : loss + (nonzeroSumset s).card = D + U := by
    rw [← hCard, show loss = (∑ x ∈ t, deficit x) from rfl, ← Finset.sum_add_distrib]
    calc
      (∑ x ∈ t, (deficit x + indicator x)) = ∑ x ∈ t, (diagonal s x + ascending s x) :=
        Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hind_le x))
      _ = D + U := by rw [Finset.sum_add_distrib, hd]
  have hupper : (∑ x ∈ t, (reps s x)^2) ≤ D+4*U+2*B*loss := by
    calc
      _ ≤ ∑ x ∈ t, (diagonal s x + 4*ascending s x + 2*B*deficit x) :=
        Finset.sum_le_sum fun x _ => by
          simpa [deficit, indicator, reps_decomp] using local_upper B (diagonal s x)
            (ascending s x) (by simpa only [← reps_decomp] using reps_le_card s x)
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, U, loss]
  have hE : energy s = Z^2 + ∑ x ∈ t, (reps s x)^2 := by
    simpa [energy, t, Z, offZero, reps_zero_arbitrary] using
      (Finset.add_sum_erase (Finset.univ : Finset (ZMod r)) (fun x => (reps s x)^2)
        (Finset.mem_univ (0 : ZMod r))).symm
  have hbase : Z^2 + 2*M - D = Z^2 + D + 4*U := by omega
  have hdeficit : M+D - 2*(nonzeroSumset s).card = 2*loss := by omega
  change energy s - (Z^2 + 2*M - D) ≤ B * (M+D - 2*(nonzeroSumset s).card)
  rw [hdeficit, show B * (2*loss) = 2*B*loss by ring]
  omega

end SymmetricEnergy
