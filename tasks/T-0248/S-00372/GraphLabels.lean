import Mathlib.Algebra.Group.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A connected finite graph with a chosen rooted spanning tree is encoded after
enumerating its nonroot vertices by Fin k and its off-tree edges by Fin h. The root
is none. Each nonroot vertex indexes its incoming tree edge, and its parent has
smaller depth. Conversely any rooted spanning tree supplies such data by using
distance to the root. Tree-edge orientations are arbitrary; each chord stores
its ordered endpoints. The arguments also cover inputs with extra parallel edges.
There are n=k+1 vertices and m=k+h edges. All r^(k+h) assignments of labels to
oriented edges have equal probability under independent uniform labeling. -/


namespace FundCycles

/-- Each nonroot vertex has one parent, and every parent step strictly decreases depth. -/
structure RootedTree (k h : ℕ) where
  parent : Fin k → Option (Fin k)
  depth : Option (Fin k) → ℕ
  decreases : ∀ i, depth (parent i) < depth (some i)
  reversed : Fin k → Bool
  src : Fin h → Option (Fin k)
  dst : Fin h → Option (Fin k)

variable {k h : ℕ} {A E : Type*} [AddCommGroup A]

/-- The Boolean is true when the walk traverses the edge against its chosen orientation. -/
def signed (lab : E → A) (a : E × Bool) : A := if a.2 then -(lab a.1) else lab a.1

def walkSum (lab : E → A) : List (E × Bool) → A
  | [] => 0
  | a :: xs => signed lab a + walkSum lab xs

def backward : List (E × Bool) → List (E × Bool)
  | [] => []
  | a :: xs => backward xs ++ [(a.1, !a.2)]

theorem walkSum_append (lab : E → A) (xs ys : List (E × Bool)) :
    walkSum lab (xs ++ ys) = walkSum lab xs + walkSum lab ys := by
  induction xs with
  | nil => simp [walkSum]
  | cons a xs ih => simp [walkSum, ih, add_assoc]

theorem walkSum_backward (lab : E → A) (xs : List (E × Bool)) :
    walkSum lab (backward xs) = -walkSum lab xs := by
  induction xs with
  | nil => simp [backward, walkSum]
  | cons a xs ih =>
    obtain ⟨e, b⟩ := a
    cases b <;> simp [backward, walkSum_append, walkSum, signed, ih]

/-- The root path is constructed by appending the parent edge to its parent's root path. -/
def rootWalk (T : RootedTree k h) : Option (Fin k) → List (Fin k × Bool)
  | none => []
  | some i => rootWalk T (T.parent i) ++ [(i, T.reversed i)]
termination_by v => T.depth v
decreasing_by exact T.decreases i

@[simp] theorem rootWalk_none (T : RootedTree k h) : rootWalk T none = [] := by
  rw [rootWalk]

theorem rootWalk_some (T : RootedTree k h) (i : Fin k) :
    rootWalk T (some i) = rootWalk T (T.parent i) ++ [(i, T.reversed i)] := by
  rw [rootWalk]

def integrate (T : RootedTree k h) (t : Fin k → A) (v : Option (Fin k)) : A :=
  walkSum t (rootWalk T v)

@[simp] theorem integrate_root (T : RootedTree k h) (t : Fin k → A) : integrate T t none = 0 := by
  simp [integrate, walkSum]

theorem integrate_some (T : RootedTree k h) (t : Fin k → A) (i : Fin k) :
    integrate T t (some i) = integrate T t (T.parent i) + signed t (i,T.reversed i) := by
  simp only [integrate, rootWalk_some, walkSum_append, walkSum, add_zero]

def gradientTree (T : RootedTree k h) (φ : Option (Fin k) → A) (i : Fin k) : A :=
  if T.reversed i then φ (T.parent i) - φ (some i) else φ (some i) - φ (T.parent i)

def gradientChord (T : RootedTree k h) (φ : Option (Fin k) → A) (j : Fin h) : A :=
  φ (T.dst j) - φ (T.src j)

def gradient (T : RootedTree k h) (φ : Option (Fin k) → A) :
    (Fin k → A) × (Fin h → A) := (gradientTree T φ, gradientChord T φ)

theorem gradient_integrate_tree (T : RootedTree k h) (t : Fin k → A) (i : Fin k) :
    gradientTree T (integrate T t) i = t i := by
  cases hb : T.reversed i <;> simp [gradientTree, integrate_some, signed, hb]

/-- Summing a gradient along a root path telescopes, including all reversed tree orientations. -/
theorem integrate_gradient (T : RootedTree k h) (φ : Option (Fin k) → A) :
    (v : Option (Fin k)) → integrate T (gradientTree T φ) v = φ v - φ none
  | none => by simp
  | some i => by
    rw [integrate_some, integrate_gradient T φ (T.parent i)]
    cases hb : T.reversed i <;> simp [signed, gradientTree, hb]
termination_by v => T.depth v
decreasing_by exact T.decreases i

private def treeStep (a : Fin k × Bool) : (Fin k ⊕ Fin h) × Bool := (Sum.inl a.1, a.2)

private theorem sum_lifted (t : Fin k → A) (c : Fin h → A) (xs : List (Fin k × Bool)) :
    walkSum (Sum.elim t c) (xs.map treeStep) = walkSum t xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [walkSum, ih, signed, treeStep]

/-- Walk from the root to the chord source, traverse the chord, and retrace the root path
from its target. The two root paths may have a common prefix, whose contributions cancel. -/
def fundamentalWalk (T : RootedTree k h) (j : Fin h) : List ((Fin k ⊕ Fin h) × Bool) :=
  (rootWalk T (T.src j)).map treeStep ++ [(Sum.inr j, false)] ++
    (backward (rootWalk T (T.dst j))).map treeStep

def cycleSum (T : RootedTree k h) (t : Fin k → A) (c : Fin h → A) (j : Fin h) : A :=
  walkSum (Sum.elim t c) (fundamentalWalk T j)

theorem cycleSum_eq (T : RootedTree k h) (t : Fin k → A) (c : Fin h → A) (j : Fin h) :
    cycleSum T t c j = c j - gradientChord T (integrate T t) j := by
  simp only [cycleSum, fundamentalWalk, walkSum_append, sum_lifted, walkSum_backward,
    walkSum, signed, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero, gradientChord, integrate]
  abel

theorem fundamental_cycles_iff (T : RootedTree k h) (t : Fin k → A) (c : Fin h → A) :
    (∀ j, cycleSum T t c j = 0) ↔
      ∃ φ : Option (Fin k) → A, (∀ i, t i = gradientTree T φ i) ∧
        (∀ j, c j = gradientChord T φ j) := by
  constructor
  · intro hz
    refine ⟨integrate T t, fun i => (gradient_integrate_tree T t i).symm, ?_⟩
    intro j
    exact sub_eq_zero.mp ((cycleSum_eq T t c j).symm.trans (hz j))
  · rintro ⟨φ, ht, hc⟩ j
    have ht' : t = gradientTree T φ := funext ht
    rw [cycleSum_eq, ht', hc j]
    simp only [gradientChord, integrate_gradient]
    abel

theorem gradient_eq_iff (T : RootedTree k h) (u v : Option (Fin k) → A) :
    gradient T u = gradient T v ↔ ∃ c : A, ∀ w, u w = v w + c := by
  constructor
  · intro he
    have ht : gradientTree T u = gradientTree T v := congrArg Prod.fst he
    refine ⟨u none - v none, fun w => ?_⟩
    have hu := integrate_gradient T u w
    rw [ht, integrate_gradient] at hu
    calc
      u w = (u w - u none) + u none := by abel
      _ = (v w - v none) + u none := by rw [hu]
      _ = v w + (u none - v none) := by abel
  · rintro ⟨c, hc⟩
    apply Prod.ext
    · funext i
      change gradientTree T u i = gradientTree T v i
      cases hb : T.reversed i <;> simp [gradientTree, hb, hc]
    · funext j
      change gradientChord T u j = gradientChord T v j
      simp only [gradientChord, hc]
      abel

end FundCycles

namespace RootedCount

abbrev Potential (k r : ℕ) := Option (Fin k) → ZMod r

abbrev Labels (k h r : ℕ) := (Fin k → ZMod r) × (Fin h → ZMod r)

abbrev Normalized (k r : ℕ) := {u : Potential k r // u none = 0}

def normalizedEquiv (k r : ℕ) : Normalized k r ≃ (Fin k → ZMod r) where
  toFun u := fun i => u.1 (some i)
  invFun v := ⟨fun | none => 0 | some i => v i, rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext w
    cases w with
    | none => exact u.2.symm
    | some i => rfl
  right_inv _ := rfl

def normalize {k r : ℕ} (u : Potential k r) : Normalized k r :=
  ⟨fun w => u w - u none, sub_self _⟩

def ConstantFibers {k r : ℕ} {L : Type*} (grad : Potential k r → L) : Prop :=
  ∀ u v, grad u = grad v ↔ ∃ c : ZMod r, ∀ w, u w = v w + c

variable {k h r : ℕ} {L : Type*}

private theorem normalized_inj (grad : Potential k r → L) (hgrad : ConstantFibers grad)
    {u v : Normalized k r} (hg : grad u.1 = grad v.1) : u = v := by
  obtain ⟨c,hc⟩ := (hgrad _ _).mp hg
  have hroot := hc none
  rw [u.2,v.2,zero_add] at hroot
  apply Subtype.ext
  funext w
  simpa only [← hroot, add_zero] using hc w

private theorem normalize_preserves (grad : Potential k r → L) (hgrad : ConstantFibers grad)
    (u : Potential k r) : grad (normalize u).1 = grad u := by
  apply (hgrad _ _).mpr
  exact ⟨-u none, fun w => sub_eq_add_neg _ _⟩

/-- Every consistent labeling has exactly one potential with zero root value. -/
theorem unique_normalized (grad : Potential k r → L) (hgrad : ConstantFibers grad)
    (y : L) (hy : y ∈ Set.range grad) :
    ∃! u : Normalized k r, grad u.1 = y := by
  obtain ⟨v,rfl⟩ := hy
  refine ⟨normalize v, normalize_preserves grad hgrad v, ?_⟩
  intro u hu
  exact normalized_inj grad hgrad (hu.trans (normalize_preserves grad hgrad v).symm)

private noncomputable def rangeEquiv (grad : Potential k r → L) (hgrad : ConstantFibers grad) :
    Normalized k r ≃ Set.range grad := by
  apply Equiv.ofBijective (fun u : Normalized k r => (⟨grad u.1, u.1, rfl⟩ : Set.range grad))
  constructor
  · intro u v huv
    exact normalized_inj grad hgrad (congrArg Subtype.val huv)
  · intro y
    obtain ⟨u,hu,_⟩ := unique_normalized grad hgrad y.1 y.2
    exact ⟨u, Subtype.ext hu⟩

/-- For a fixed potential, the shifts producing the same labels are parametrized
by their change at the root. -/
private def fiberEquiv (grad : Potential k r → L) (hgrad : ConstantFibers grad)
    (u : Potential k r) : {v : Potential k r // grad v = grad u} ≃ ZMod r where
  toFun v := v.1 none - u none
  invFun c := ⟨fun w => u w + c, (hgrad _ _).mpr ⟨c,fun _ => rfl⟩⟩
  left_inv v := by
    obtain ⟨c,hc⟩ := (hgrad _ _).mp v.2
    apply Subtype.ext
    funext w
    change u w + (v.1 none - u none) = v.1 w
    rw [hc none,hc w]
    abel
  right_inv c := by
    change u none + c - u none = c
    abel

theorem range_count [Fact r.Prime] (grad : Potential k r → L) (hgrad : ConstantFibers grad) :
    Nat.card (Set.range grad) = r ^ k := by
  calc
    Nat.card (Set.range grad) = Nat.card (Fin k → ZMod r) :=
      Nat.card_congr ((rangeEquiv grad hgrad).symm.trans (normalizedEquiv k r))
    _ = r ^ k := by simp [Nat.card_eq_fintype_card, ZMod.card]

theorem fiber_count [Fact r.Prime] (grad : Potential k r → L) (hgrad : ConstantFibers grad)
    (y : L) (hy : y ∈ Set.range grad) : Nat.card {u : Potential k r // grad u = y} = r := by
  obtain ⟨v,rfl⟩ := hy
  calc
    Nat.card {u : Potential k r // grad u = grad v} = Nat.card (ZMod r) :=
      Nat.card_congr (fiberEquiv grad hgrad v)
    _ = r := by simp [Nat.card_eq_fintype_card, ZMod.card]

theorem label_count (k h r : ℕ) [Fact r.Prime] : Nat.card (Labels k h r) = r ^ (k+h) := by
  simp [Labels, Nat.card_eq_fintype_card, ZMod.card, pow_add]

/-- All edge labels are equally likely. The exponent is edges minus vertices plus one. -/
theorem consistent_probability [Fact r.Prime] (grad : Potential k r → Labels k h r)
    (hgrad : ConstantFibers grad) :
    (Nat.card (Set.range grad) : ℚ) / (Nat.card (Labels k h r) : ℚ) =
      1 / (r : ℚ) ^ ((k+h)-((k+1)-1)) := by
  have hr : (r : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime r).ne_zero
  have he : (k+h)-((k+1)-1) = h := by omega
  rw [range_count grad hgrad, label_count, he, Nat.cast_pow, Nat.cast_pow, pow_add]
  field_simp

theorem tree_probability [Fact r.Prime] (grad : Potential k r → Labels k 0 r)
    (hgrad : ConstantFibers grad) :
    (Nat.card (Set.range grad) : ℚ) / (Nat.card (Labels k 0 r) : ℚ) = 1 := by
  simpa using consistent_probability grad hgrad

theorem singleton_count [Fact r.Prime] (grad : Potential 0 r → L) (hgrad : ConstantFibers grad) :
    Nat.card (Set.range grad) = 1 := by
  simpa using range_count grad hgrad

end RootedCount

namespace GraphLabelCount

open FundCycles

variable {k h r : ℕ} [Fact r.Prime]

omit [Fact r.Prime] in
private theorem gradient_fibers (T : RootedTree k h) :
    RootedCount.ConstantFibers (r := r) (gradient T) := gradient_eq_iff T

theorem consistent_count (T : RootedTree k h) :
    Nat.card (Set.range (gradient T : RootedCount.Potential k r → RootedCount.Labels k h r)) =
      r ^ ((k + 1) - 1) := by
  simpa using RootedCount.range_count (gradient T) (gradient_fibers (r := r) T)

theorem potentials_per_label (T : RootedTree k h) (y : RootedCount.Labels k h r)
    (hy : y ∈ Set.range (gradient T)) :
    Nat.card {u : RootedCount.Potential k r // gradient T u = y} = r :=
  RootedCount.fiber_count (gradient T) (gradient_fibers T) y hy

omit [Fact r.Prime] in
theorem normalized_unique (T : RootedTree k h) (y : RootedCount.Labels k h r)
    (hy : y ∈ Set.range (gradient T)) :
    ∃! u : RootedCount.Normalized k r, gradient T u.1 = y :=
  RootedCount.unique_normalized (gradient T) (gradient_fibers T) y hy

theorem uniform_probability (T : RootedTree k h) :
    (Nat.card (Set.range (gradient T : RootedCount.Potential k r → RootedCount.Labels k h r)) : ℚ) /
      (Nat.card (RootedCount.Labels k h r) : ℚ) =
      1 / (r : ℚ) ^ ((k+h)-((k+1)-1)) :=
  RootedCount.consistent_probability (gradient T) (gradient_fibers T)

theorem tree_is_certain (T : RootedTree k 0) :
    (Nat.card (Set.range (gradient T : RootedCount.Potential k r → RootedCount.Labels k 0 r)) : ℚ) /
      (Nat.card (RootedCount.Labels k 0 r) : ℚ) = 1 :=
  RootedCount.tree_probability (gradient T) (gradient_fibers T)

theorem singleton_has_one_label (T : RootedTree 0 0) :
    Nat.card (Set.range (gradient T : RootedCount.Potential 0 r → RootedCount.Labels 0 0 r)) = 1 :=
  RootedCount.singleton_count (gradient T) (gradient_fibers T)

end GraphLabelCount


