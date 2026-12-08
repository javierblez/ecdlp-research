import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card


open scoped BigOperators

namespace T0236

inductive Tree (F : Type*) where
  | leaf (candidates : Finset F)
  | test (a b : F) (yes no : Tree F)

namespace Tree

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def depth : Tree F → ℕ
  | .leaf _ => 0
  | .test _ _ y n => max y.depth n.depth + 1

def width : Tree F → ℕ
  | .leaf s => s.card
  | .test _ _ y n => max y.width n.width

def output (x : F) : Tree F → Finset F
  | .leaf s => s
  | .test a b y n => if a*x + b = 0 then output x y else output x n

def winners (t : Tree F) : Finset F :=
  Finset.univ.filter fun x => x ∈ output x t

@[simp] theorem mem_winners (t : Tree F) (x : F) :
    x ∈ winners t ↔ x ∈ output x t := by simp [winners]

-- Follow the forced branch for a constant test, and the negative branch otherwise.
def baseLeaf : Tree F → Finset F
  | .leaf s => s
  | .test a b y n => if a = 0 ∧ b = 0 then baseLeaf y else baseLeaf n

def exceptions : Tree F → Finset F
  | .leaf _ => ∅
  | .test a b y n =>
    if a = 0 then (if b = 0 then exceptions y else exceptions n)
    else insert (-b / a) (exceptions n)

omit [Fintype F] in
theorem outside_follows (t : Tree F) (x : F) (h : x ∉ exceptions t) :
    output x t = baseLeaf t := by
  induction t with
  | leaf s => rfl
  | test a b y n iy ineg =>
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · simpa [output, baseLeaf, hb] using iy (by simpa [exceptions, hb] using h)
      · simpa [output, baseLeaf, hb] using ineg (by simpa [exceptions, hb] using h)
    · have hskip : x ≠ -b / a ∧ x ∉ exceptions n := by
        simpa [exceptions, ha] using h
      have htest : a*x + b ≠ 0 := by
        intro hz
        apply hskip.1
        apply (eq_div_iff ha).2
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left hz
      simpa [output, baseLeaf, ha, htest] using ineg hskip.2

omit [Fintype F] in
theorem card_exceptions_le (t : Tree F) : (exceptions t).card ≤ t.depth := by
  induction t with
  | leaf s => simp [exceptions, depth]
  | test a b y n iy ineg =>
    have hy := Nat.le_max_left y.depth n.depth
    have hn := Nat.le_max_right y.depth n.depth
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp only [exceptions, ha, hb, ite_true, ite_false, depth] <;> omega
    · have hi := Finset.card_insert_le (-b/a) (exceptions n)
      simp only [exceptions, ha, ite_false, depth]
      omega

omit [Fintype F] in
theorem card_baseLeaf_le (t : Tree F) : (baseLeaf t).card ≤ t.width := by
  induction t with
  | leaf s => exact le_rfl
  | test a b y n iy ineg =>
    by_cases h : a = 0 ∧ b = 0
    · simpa [baseLeaf, width, h] using iy.trans (Nat.le_max_left y.width n.width)
    · simpa [baseLeaf, width, h] using ineg.trans (Nat.le_max_right y.width n.width)

theorem winners_subset (t : Tree F) : winners t ⊆ exceptions t ∪ baseLeaf t := by
  intro x hx
  by_cases he : x ∈ exceptions t
  · exact Finset.mem_union.mpr (Or.inl he)
  · exact Finset.mem_union.mpr (Or.inr (outside_follows t x he ▸ (mem_winners t x).mp hx))

theorem winners_outside_leaf (t : Tree F) :
    ((winners t) \ (baseLeaf t)).card ≤ t.depth := by
  refine (Finset.card_le_card ?_).trans (card_exceptions_le t)
  intro x hx
  obtain ⟨hw, hb⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp (winners_subset t hw)).resolve_right hb

theorem card_winners_le (t : Tree F) : (winners t).card ≤ t.depth + t.width := by
  exact (Finset.card_le_card (winners_subset t)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_exceptions_le t) (card_baseLeaf_le t)))

omit [Fintype F] in
theorem output_le_width (t : Tree F) (x : F) : (output x t).card ≤ t.width := by
  induction t with
  | leaf s => exact le_rfl
  | test a b y n iy ineg =>
    by_cases h : a*x + b = 0
    · simpa [output, width, h] using iy.trans (Nat.le_max_left y.width n.width)
    · simpa [output, width, h] using ineg.trans (Nat.le_max_right y.width n.width)

theorem zero_width (t : Tree F) (h : t.width ≤ 0) : winners t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ho : (output x t).card = 0 := Nat.eq_zero_of_le_zero ((output_le_width t x).trans h)
  have he := Finset.card_eq_zero.mp ho
  simpa [he] using (mem_winners t x).mp hx

-- Every set within the cardinality bound can be realized exactly.
theorem realize (m L : ℕ) (hL : 1 ≤ L) (s : Finset F) (hs : s.card ≤ m + L) :
    ∃ t : Tree F, t.depth ≤ m ∧ t.width ≤ L ∧ winners t = s := by
  induction m generalizing s with
  | zero =>
    exact ⟨.leaf s, le_rfl, (by simpa [width] using hs),
      (by ext x; simp [output])⟩
  | succ m ih =>
    by_cases hsmall : s.card ≤ L
    · exact ⟨.leaf s, Nat.zero_le _, hsmall, (by ext x; simp [output])⟩
    · have hpos : 0 < s.card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hrest : (s.erase p).card ≤ m + L := by
        rw [Finset.card_erase_of_mem hp]
        omega
      obtain ⟨t, hd, hw, ht⟩ := ih (s.erase p) hrest
      refine ⟨.test 1 (-p) (.leaf {p}) t, ?_, ?_, ?_⟩
      · simpa [depth] using Nat.succ_le_succ hd
      · simpa [width] using (max_le hL hw)
      · ext x
        by_cases hx : x = p
        · subst x
          simp [output, hp]
        · have hz : (1 : F)*x + -p ≠ 0 := by
            simpa [one_mul, ← sub_eq_add_neg, sub_eq_zero] using hx
          have he : x ∈ output x t ↔ x ∈ s := by
            rw [← mem_winners, ht]
            simp [hx]
          simpa only [mem_winners, output, ite_eq_right hz] using he

end Tree

/-- Select exactly as many of the largest masses as the budget and the domain allow. -/
theorem exists_topWeights {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℚ) (hw : ∀ x, 0 ≤ w x) (k : ℕ) :
    ∃ s : Finset α, s.card = min (Fintype.card α) k ∧
      ∀ t : Finset α, t.card ≤ k → (∑ x ∈ t, w x) ≤ ∑ x ∈ s, w x := by
  classical
  let n := min (Fintype.card α) k
  have hn : n ≤ (Finset.univ : Finset α).card := min_le_left _ _
  let candidates := (Finset.univ : Finset α).powersetCard n
  obtain ⟨seed, hseed, hcard⟩ := Finset.exists_subset_card_eq hn
  have hnonempty : candidates.Nonempty := ⟨seed, Finset.mem_powersetCard.mpr ⟨hseed, hcard⟩⟩
  obtain ⟨s, hs, hmax⟩ :=
    candidates.exists_max_image (fun u : Finset α => ∑ x ∈ u, w x) hnonempty
  refine ⟨s, (Finset.mem_powersetCard.mp hs).2, ?_⟩
  intro t ht
  have ht' : t.card ≤ n := le_min (Finset.card_le_univ t) ht
  obtain ⟨u, htu, hu, hucard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht' hn
  exact (Finset.sum_le_sum_of_subset_of_nonneg htu (fun x _ _ => hw x)).trans
    (hmax u (Finset.mem_powersetCard.mpr ⟨hu, hucard⟩))

/-- Every chosen weight dominates every omitted weight, even in the presence of ties. -/
theorem selected_weight_ge {α : Type*} [DecidableEq α] (w : α → ℚ)
    {s : Finset α} {k : ℕ} (hcard : s.card ≤ k)
    (hmax : ∀ t : Finset α, t.card ≤ k → (∑ z ∈ t, w z) ≤ ∑ z ∈ s, w z)
    {x y : α} (hx : x ∈ s) (hy : y ∉ s) : w y ≤ w x := by
  have hy' : y ∉ s.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  have hbudget : (insert y (s.erase x)).card ≤ k := by
    rwa [Finset.card_insert_of_notMem hy', Finset.card_erase_add_one hx]
  have h := hmax _ hbudget
  rw [Finset.sum_insert hy', ← Finset.add_sum_erase s w hx] at h
  exact le_of_add_le_add_right h

structure Prior (F : Type*) [Fintype F] where
  weight : F → ℚ
  nonneg : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def successMass (p : Prior F) (t : Tree F) : ℚ :=
  ∑ x ∈ t.winners, p.weight x

def attainable (p : Prior F) (m L : ℕ) : Set ℚ :=
  {v | ∃ t : Tree F, t.depth ≤ m ∧ t.width ≤ L ∧ successMass p t = v}

/-- The selected set has exactly the indicated size and every selected weight is
at least every omitted weight. Its total is the greatest achievable list-success mass. -/
theorem sharp (p : Prior F) (m L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset F, s.card = min (Fintype.card F) (m + L) ∧
      (∀ x ∈ s, ∀ y ∉ s, p.weight y ≤ p.weight x) ∧
      IsGreatest (attainable p m L) (∑ x ∈ s, p.weight x) := by
  obtain ⟨s, hs, hmax⟩ := exists_topWeights p.weight p.nonneg (m + L)
  have hk : s.card ≤ m + L := hs.trans_le (min_le_right _ _)
  obtain ⟨t, hd, hw, ht⟩ := Tree.realize m L hL s hk
  refine ⟨s, hs, fun x hx y hy => selected_weight_ge p.weight hk hmax hx hy,
    ⟨⟨t, hd, hw, by simp [successMass, ht]⟩, ?_⟩⟩
  intro v hv
  obtain ⟨u, hu, hl, rfl⟩ := hv
  exact hmax u.winners ((Tree.card_winners_le u).trans (Nat.add_le_add hu hl))

theorem zero_list_optimum (p : Prior F) (m : ℕ) :
    IsGreatest (attainable p m 0) 0 := by
  refine ⟨⟨.leaf ∅, Nat.zero_le _, by simp [Tree.width],
    by simp [successMass, Tree.winners, Tree.output]⟩, ?_⟩
  intro v hv
  obtain ⟨u, _, hu, rfl⟩ := hv
  simp [successMass, Tree.zero_width u hu]

theorem zero_tests (p : Prior F) (L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset F, s.card = min (Fintype.card F) L ∧
      (∀ x ∈ s, ∀ y ∉ s, p.weight y ≤ p.weight x) ∧
      IsGreatest (attainable p 0 L) (∑ x ∈ s, p.weight x) := by
  simpa using sharp p 0 L hL

theorem saturated (p : Prior F) (m L : ℕ) (hL : 1 ≤ L)
    (h : Fintype.card F ≤ m + L) : IsGreatest (attainable p m L) 1 := by
  obtain ⟨s, hs, _, ho⟩ := sharp p m L hL
  have hu : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
    (by simp [hs, min_eq_left h])
  simpa [hu, p.normalized] using ho

theorem prime_field (r : ℕ) [Fact r.Prime] (p : Prior (ZMod r)) (m L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset (ZMod r), s.card = min r (m + L) ∧
      (∀ x ∈ s, ∀ y ∉ s, p.weight y ≤ p.weight x) ∧
      IsGreatest (attainable p m L) (∑ x ∈ s, p.weight x) := by
  simpa only [ZMod.card] using sharp p m L hL

end T0236

