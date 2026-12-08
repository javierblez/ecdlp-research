import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

namespace AffineMomentOne

open scoped BigOperators

universe u v

/-- A `q`-element subset with no repeated first coordinate. -/
def GoodOne (I : Type u) (J : Type v) (q : ℕ) :=
  {s : Finset (I × J) // s.card = q ∧ Set.InjOn Prod.fst (s : Set (I × J))}

/-- A `q`-element set of rows and one column assigned to each row. -/
abbrev RowChoice (I : Type u) (J : Type v) (q : ℕ) :=
  Σ r : {s : Finset I // s.card = q}, r.val → J

variable {I : Type u} {J : Type v} {q : ℕ}

private def graph (r : Finset I) (f : r → J) : Finset (I × J) :=
  let embed : r ↪ I × J :=
    ⟨fun (i : r) => ((i : I), f i), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  r.attach.map embed

private theorem mem_graph_iff {r : Finset I} {f : r → J} {x : I × J} :
    x ∈ graph r f ↔ ∃ i : r, ((i : I), f i) = x := by
  rw [graph, Finset.mem_map]
  exact ⟨fun ⟨i, _, heq⟩ => ⟨i, heq⟩, fun ⟨i, heq⟩ => ⟨i, Finset.mem_attach _ _, heq⟩⟩

private theorem graph_card (r : Finset I) (f : r → J) : (graph r f).card = r.card := by
  simp [graph]

private theorem graph_injOn (r : Finset I) (f : r → J) :
    Set.InjOn Prod.fst (graph r f : Set (I × J)) := by
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := mem_graph_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_graph_iff.mp hy
  have hij : i = j := Subtype.ext hxy
  subst j
  rfl

private theorem image_fst_graph [DecidableEq I] (r : Finset I) (f : r → J) :
    (graph r f).image Prod.fst = r := by
  ext i
  constructor
  · intro hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨row, rfl⟩ := mem_graph_iff.mp hx
    exact row.property
  · intro hi
    let row : r := ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨(i, f row), mem_graph_iff.mpr ⟨row, rfl⟩, rfl⟩

private def toGoodOne (choice : RowChoice I J q) : GoodOne I J q :=
  ⟨graph choice.1.val choice.2, (graph_card _ _).trans choice.1.property, graph_injOn _ _⟩

private theorem toGoodOne_injective [DecidableEq I] :
    Function.Injective (toGoodOne : RowChoice I J q → GoodOne I J q) := by
  rintro ⟨r, f⟩ ⟨r', f'⟩ heq
  have hgraph : graph r.val f = graph r'.val f' := congrArg Subtype.val heq
  have hrows : r = r' := Subtype.ext (by
    calc
      r.val = (graph r.val f).image Prod.fst := (image_fst_graph _ _).symm
      _ = (graph r'.val f').image Prod.fst := by rw [hgraph]
      _ = r'.val := image_fst_graph _ _)
  subst r'
  have hcols : f = f' := by
    funext row
    have hmem : ((row : I), f row) ∈ graph r.val f' := by
      rw [← hgraph]
      exact mem_graph_iff.mpr ⟨row, rfl⟩
    obtain ⟨row', heq⟩ := mem_graph_iff.mp hmem
    have hrow : row' = row := Subtype.ext (congrArg Prod.fst heq)
    subst row'
    exact (congrArg Prod.snd heq).symm
  subst f'
  rfl

private theorem toGoodOne_surjective [DecidableEq I] :
    Function.Surjective (toGoodOne : RowChoice I J q → GoodOne I J q) := by
  intro s
  let r : Finset I := s.val.image Prod.fst
  have hr : r.card = q := (Finset.card_image_iff.mpr s.property.2).trans s.property.1
  have hexists (i : r) : ∃ x ∈ s.val, x.1 = (i : I) := Finset.mem_image.mp i.property
  let pick (i : r) : I × J := Classical.choose (hexists i)
  have hpick (i : r) : pick i ∈ s.val := (Classical.choose_spec (hexists i)).1
  have hrow (i : r) : (pick i).1 = (i : I) := (Classical.choose_spec (hexists i)).2
  let f (i : r) : J := (pick i).2
  refine ⟨⟨⟨r, hr⟩, f⟩, Subtype.ext ?_⟩
  change graph r f = s.val
  ext x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := mem_graph_iff.mp hx
    have heq : ((i : I), f i) = pick i := Prod.ext (hrow i).symm rfl
    rw [heq]
    exact hpick i
  · intro hx
    let i : r := ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have heq : pick i = x := s.property.2 (hpick i) hx (hrow i)
    have hcol : f i = x.2 := congrArg (fun p : I × J => p.2) heq
    exact mem_graph_iff.mpr ⟨i, Prod.ext rfl hcol⟩

/-- The graph construction is a bijection from row choices to admissible subsets. -/
noncomputable def graphEquiv (I : Type u) (J : Type v) (q : ℕ) :
    RowChoice I J q ≃ GoodOne I J q := by
  classical
  exact Equiv.ofBijective toGoodOne ⟨toGoodOne_injective, toGoodOne_surjective⟩

noncomputable instance [Fintype I] [Fintype J] : Fintype (GoodOne I J q) := by
  classical
  unfold GoodOne
  infer_instance

/-- Counts `q`-element subsets with distinct first coordinates for every `q`. -/
theorem card_goodOne (I : Type u) (J : Type v) [Fintype I] [Fintype J] (q : ℕ) :
    Fintype.card (GoodOne I J q) = (Fintype.card I).choose q * (Fintype.card J) ^ q := by
  classical
  have hfiber (r : {s : Finset I // s.card = q}) :
      Fintype.card (r.val → J) = (Fintype.card J) ^ q := by
    rw [Fintype.card_pi]
    simp [r.property]
  calc
    Fintype.card (GoodOne I J q) = Fintype.card (RowChoice I J q) :=
      Fintype.card_congr (graphEquiv I J q).symm
    _ = ∑ r : {s : Finset I // s.card = q}, Fintype.card (r.val → J) := Fintype.card_sigma
    _ = (Fintype.card I).choose q * (Fintype.card J) ^ q := by simp [hfiber]

end AffineMomentOne

open scoped BigOperators

namespace AffineMomentTwo

/-- A sample of `q` distinct points with no repeated value in either coordinate. -/
def GoodTwo (I J : Type*) (q : ℕ) :=
  {s : Finset (I × J) // s.card = q ∧ Set.InjOn Prod.fst (s : Set (I × J)) ∧
    Set.InjOn Prod.snd (s : Set (I × J))}

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private abbrev Chosen (I : Type*) [Fintype I] (q : ℕ) :=
  ↥((Finset.univ : Finset I).powersetCard q)

private abbrev MatchingData (I J : Type*) [Fintype I] [Fintype J] (q : ℕ) :=
  Σ r : Chosen I q, Σ c : Chosen J q, (↥(r.val) ≃ ↥(c.val))

/-- An injective map on a finite set identifies that set with its image. -/
private noncomputable def imageEquiv {A B : Type*} [DecidableEq B] (s : Finset A)
    (f : A → B) (hf : Set.InjOn f (s : Set A)) : ↥s ≃ ↥(s.image f) :=
  Equiv.ofBijective (fun x : ↥s => ⟨f x.val, Finset.mem_image_of_mem f x.prop⟩) (by
    constructor
    · intro x y heq
      exact Subtype.ext (hf x.prop y.prop (congrArg Subtype.val heq))
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.prop
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

private def graphPairs {r : Finset I} {c : Finset J} (e : ↥r ≃ ↥c) : Finset (I × J) :=
  (Finset.univ : Finset ↥r).image fun x => (x.val, (e x).val)

private theorem mem_graphPairs {r : Finset I} {c : Finset J} (e : ↥r ≃ ↥c) (p : I × J) :
    p ∈ graphPairs e ↔ ∃ x : ↥r, (x.val, (e x).val) = p := by
  simp [graphPairs]

private theorem graphRows {r : Finset I} {c : Finset J} (e : ↥r ≃ ↥c) :
    (graphPairs e).image Prod.fst = r := by
  ext i
  constructor
  · intro hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨x, rfl⟩ := (mem_graphPairs e p).mp hp
    exact x.prop
  · intro hi
    let x : ↥r := ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨(i, (e x).val), (mem_graphPairs e _).mpr ⟨x, rfl⟩, rfl⟩

private theorem graphCols {r : Finset I} {c : Finset J} (e : ↥r ≃ ↥c) :
    (graphPairs e).image Prod.snd = c := by
  ext j
  constructor
  · intro hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨x, rfl⟩ := (mem_graphPairs e p).mp hp
    exact (e x).prop
  · intro hj
    let x := e.symm ⟨j, hj⟩
    have he : (e x).val = j := by simp [x]
    exact Finset.mem_image.mpr ⟨(x.val, (e x).val), (mem_graphPairs e _).mpr ⟨x, rfl⟩, he⟩

variable [Fintype I] [Fintype J]

private def decode {q : ℕ} (d : MatchingData I J q) : GoodTwo I J q := by
  rcases d with ⟨r, c, e⟩
  refine ⟨graphPairs e, ?_, ?_, ?_⟩
  · unfold graphPairs
    rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_univ, Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp r.prop).2
  · intro p hp z hz h
    obtain ⟨x, rfl⟩ := (mem_graphPairs e p).mp hp
    obtain ⟨y, rfl⟩ := (mem_graphPairs e z).mp hz
    have hxy : x = y := Subtype.ext h
    rw [hxy]
  · intro p hp z hz h
    obtain ⟨x, rfl⟩ := (mem_graphPairs e p).mp hp
    obtain ⟨y, rfl⟩ := (mem_graphPairs e z).mp hz
    have hxy : x = y := e.injective (Subtype.ext h)
    rw [hxy]

private theorem decode_injective {q : ℕ} :
    Function.Injective (decode : MatchingData I J q → GoodTwo I J q) := by
  rintro ⟨r, c, e⟩ ⟨r', c', e'⟩ h
  have hg : graphPairs e = graphPairs e' := congrArg Subtype.val h
  have hr : r = r' := Subtype.ext (by rw [← graphRows e, ← graphRows e', hg])
  have hc : c = c' := Subtype.ext (by rw [← graphCols e, ← graphCols e', hg])
  subst r'
  subst c'
  have he : e = e' := by
    apply Equiv.ext
    intro x
    have hm : (x.val, (e x).val) ∈ graphPairs e' := hg ▸ (mem_graphPairs e _).mpr ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (mem_graphPairs e' _).mp hm
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    subst y
    exact Subtype.ext (congrArg Prod.snd hy.symm)
  subst e'
  rfl

private theorem decode_surjective {q : ℕ} :
    Function.Surjective (decode : MatchingData I J q → GoodTwo I J q) := by
  intro s
  let r : Chosen I q := ⟨s.val.image Prod.fst, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.card_image_iff.mpr s.prop.2.1).trans s.prop.1⟩⟩
  let c : Chosen J q := ⟨s.val.image Prod.snd, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.card_image_iff.mpr s.prop.2.2).trans s.prop.1⟩⟩
  let ex : ↥(s.val) ≃ ↥(r.val) := imageEquiv _ Prod.fst s.prop.2.1
  let ey : ↥(s.val) ≃ ↥(c.val) := imageEquiv _ Prod.snd s.prop.2.2
  refine ⟨⟨r, c, ex.symm.trans ey⟩, Subtype.ext ?_⟩
  ext p
  change p ∈ graphPairs (ex.symm.trans ey) ↔ p ∈ s.val
  rw [mem_graphPairs]
  constructor
  · rintro ⟨x, rfl⟩
    have he : (x.val, ((ex.symm.trans ey) x).val) = (ex.symm x).val :=
      Prod.ext (congrArg Subtype.val (ex.apply_symm_apply x).symm) rfl
    rw [he]
    exact (ex.symm x).prop
  · intro hp
    refine ⟨ex ⟨p, hp⟩, Prod.ext rfl ?_⟩
    change (ey (ex.symm (ex ⟨p, hp⟩))).val = p.snd
    rw [Equiv.symm_apply_apply]
    rfl

/-- Choose the occupied row and column sets independently, then a bijection between them. -/
theorem card_goodTwo (q : ℕ) :
    Nat.card (GoodTwo I J q) = (Fintype.card I).choose q * (Fintype.card J).choose q * q.factorial := by
  classical
  let e : MatchingData I J q ≃ GoodTwo I J q :=
    Equiv.ofBijective decode ⟨decode_injective, decode_surjective⟩
  have hcard (r : Chosen I q) (c : Chosen J q) :
      Fintype.card (↥(r.val) ≃ ↥(c.val)) = q.factorial := by
    have hr : Fintype.card ↥(r.val) = q :=
      (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp r.prop).2
    have hc : Fintype.card ↥(c.val) = q :=
      (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp c.prop).2
    let er := Fintype.equivFinOfCardEq hr
    let ec := Fintype.equivFinOfCardEq hc
    rw [Fintype.card_equiv (er.trans ec.symm), hr]
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  simp only [MatchingData, Fintype.card_sigma]
  simp_rw [hcard, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Chosen, Fintype.card_coe,
    Finset.card_powersetCard]
  simp only [Finset.card_univ, mul_assoc]

end AffineMomentTwo

open scoped BigOperators

namespace AffineMomentDoubleCount

variable {I U : Type*} [Fintype I] [Fintype U]
variable (Good : I → U → Prop) [∀ i s, Decidable (Good i s)]

/-- Count the inputs satisfying the predicate for one member of the family. -/
def goodCount (s : U) : ℕ :=
  (Finset.univ.filter fun i => Good i s).card

/-- Count incidences in either order. -/
theorem sum_goodCount (A : ℕ)
    (hA : ∀ i, (Finset.univ.filter fun s => Good i s).card = A) :
    (∑ s : U, goodCount Good s) = Fintype.card I * A := by
  calc
    (∑ s : U, goodCount Good s) =
        ∑ s : U, ∑ i : I, if Good i s then (1 : ℕ) else 0 := by
      simp only [goodCount, Finset.sum_boole, Nat.cast_id]
    _ = ∑ i : I, ∑ s : U, if Good i s then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _i : I, A := by simp only [Finset.sum_boole, hA, Nat.cast_id]
    _ = _ := by simp [nsmul_eq_mul]

/-- Count incidences with ordered pairs of distinct inputs. -/
theorem sum_goodCount_mul_pred (B : ℕ)
    (hB : ∀ i j, i ≠ j → (Finset.univ.filter fun s => Good i s ∧ Good j s).card = B) :
    (∑ s : U, goodCount Good s * (goodCount Good s - 1)) =
      Fintype.card I * (Fintype.card I - 1) * B := by
  let pairs : Finset (I × I) := (Finset.univ : Finset I).offDiag
  have hpairs (s : U) :
      (pairs.filter fun p => Good p.1 s ∧ Good p.2 s).card =
        goodCount Good s * (goodCount Good s - 1) := by
    have hfilter : (pairs.filter fun p => Good p.1 s ∧ Good p.2 s) =
        (Finset.univ.filter fun i => Good i s).offDiag := by
      ext p
      simp only [pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, hx, hy⟩ => ⟨hx, hy, hne⟩, fun ⟨hx, hy, hne⟩ => ⟨hne, hx, hy⟩⟩
    simp only [hfilter, Finset.offDiag_card, goodCount, Nat.mul_sub, Nat.mul_one]
  calc
    (∑ s : U, goodCount Good s * (goodCount Good s - 1)) =
        ∑ s : U, ∑ p ∈ pairs, if Good p.1 s ∧ Good p.2 s then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, hpairs]
    _ = ∑ p ∈ pairs, ∑ s : U, if Good p.1 s ∧ Good p.2 s then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _p ∈ pairs, B := by
      apply Finset.sum_congr rfl
      intro p hp
      have hne := (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.sum_boole, hB _ _ hne, Nat.cast_id]
    _ = _ := by simp [pairs, Nat.mul_sub, nsmul_eq_mul]

end AffineMomentDoubleCount

namespace AffineMoments

variable {K : Type*} [Field K]

def evalAt (x : K) (f : K × K) : K := f.1 * x + f.2

/-- Evaluating at one input and keeping the slope determines the form. -/
def oneChart (x : K) : (K × K) ≃ (K × K) where
  toFun f := (evalAt x f, f.1)
  invFun v := (v.2, v.1 - v.2 * x)
  left_inv f := by
    apply Prod.ext
    · rfl
    · simp [evalAt]
  right_inv v := by
    apply Prod.ext
    · simp [evalAt]
    · rfl

private theorem eval_sub_eval (x y : K) (f : K × K) :
    evalAt y f - evalAt x f = f.1 * (y - x) := by
  unfold evalAt
  ring

/-- Two distinct evaluations give coordinates on the set of affine forms. -/
def twoChart (x y : K) (hxy : x ≠ y) : (K × K) ≃ (K × K) where
  toFun f := (evalAt x f, evalAt y f)
  invFun v := let m := (v.2 - v.1) / (y - x); (m, v.1 - m * x)
  left_inv f := by
    have hden : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hm : (evalAt y f - evalAt x f) / (y - x) = f.1 := by
      rw [eval_sub_eval, mul_div_cancel_right₀ _ hden]
    apply Prod.ext
    · exact hm
    · change evalAt x f - (evalAt y f - evalAt x f) / (y - x) * x = f.2
      rw [hm]
      simp [evalAt]
  right_inv v := by
    let m := (v.2 - v.1) / (y - x)
    have hden : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hm : m * (y - x) = v.2 - v.1 := div_mul_cancel₀ _ hden
    apply Prod.ext
    · change m * x + (v.1 - m * x) = v.1
      ring
    · change m * y + (v.1 - m * x) = v.2
      calc
        _ = m * (y - x) + v.1 := by ring
        _ = v.2 := by rw [hm]; ring

def Family (K : Type*) (q : ℕ) := {s : Finset (K × K) // s.card = q}

def Good {q : ℕ} (x : K) (s : Family K q) : Prop :=
  Set.InjOn (evalAt x) (s.val : Set (K × K))

noncomputable instance [Fintype K] (q : ℕ) : Fintype (Family K q) := by
  classical
  unfold Family
  infer_instance

private theorem map_injOn_iff {X Y Z : Type*} (e : X ≃ Y) (g : Y → Z) (s : Finset X) :
    Set.InjOn (g ∘ e) (s : Set X) ↔ Set.InjOn g (s.map e.toEmbedding : Set Y) := by
  constructor
  · intro h a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg e (h hu hv hab)
  · intro h a ha b hb hab
    have hea : e a ∈ s.map e.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
    have heb : e b ∈ s.map e.toEmbedding := Finset.mem_map.mpr ⟨b, hb, rfl⟩
    exact e.injective (h hea heb hab)

private def flattenOne {q : ℕ} (x : K) :
    {s : Family K q // Good x s} ≃
      {s : Finset (K × K) // s.card = q ∧ Set.InjOn (evalAt x) (s : Set (K × K))} where
  toFun s := ⟨s.val.val, s.val.property, s.property⟩
  invFun s := ⟨⟨s.val, s.property.1⟩, s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def flattenTwo {q : ℕ} (x y : K) :
    {s : Family K q // Good x s ∧ Good y s} ≃
      {s : Finset (K × K) // s.card = q ∧
        Set.InjOn (evalAt x) (s : Set (K × K)) ∧ Set.InjOn (evalAt y) (s : Set (K × K))} where
  toFun s := ⟨s.val.val, s.val.property, s.property⟩
  invFun s := ⟨⟨s.val, s.property.1⟩, s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def filterEquiv {U : Type*} [Fintype U] (p : U → Prop) [DecidablePred p] :
    ↥(Finset.univ.filter p) ≃ {s : U // p s} :=
  Equiv.subtypeEquivRight fun _ => by simp

end AffineMoments

namespace AffineMoments

open scoped BigOperators

variable {K : Type*} [Field K]

noncomputable instance {q : ℕ} (x : K) (s : Family K q) : Decidable (Good x s) :=
  Classical.propDecidable _

private def oneFamilyChart {q : ℕ} (x : K) :
    {s : Family K q // Good x s} ≃ AffineMomentOne.GoodOne K K q :=
  (flattenOne x).trans <| (Equiv.finsetCongr (oneChart x)).subtypeEquiv fun s => by
    change (s.card = q ∧ Set.InjOn (evalAt x) (s : Set (K × K))) ↔
      ((s.map (oneChart x).toEmbedding).card = q ∧
        Set.InjOn Prod.fst (s.map (oneChart x).toEmbedding : Set (K × K)))
    rw [Finset.card_map]
    exact and_congr Iff.rfl (map_injOn_iff (oneChart x) Prod.fst s)

private def twoFamilyChart {q : ℕ} (x y : K) (hxy : x ≠ y) :
    {s : Family K q // Good x s ∧ Good y s} ≃ AffineMomentTwo.GoodTwo K K q :=
  (flattenTwo x y).trans <| (Equiv.finsetCongr (twoChart x y hxy)).subtypeEquiv fun s => by
    change (s.card = q ∧ Set.InjOn (evalAt x) (s : Set (K × K)) ∧
      Set.InjOn (evalAt y) (s : Set (K × K))) ↔
        ((s.map (twoChart x y hxy).toEmbedding).card = q ∧
          Set.InjOn Prod.fst (s.map (twoChart x y hxy).toEmbedding : Set (K × K)) ∧
          Set.InjOn Prod.snd (s.map (twoChart x y hxy).toEmbedding : Set (K × K)))
    rw [Finset.card_map]
    exact and_congr Iff.rfl (and_congr (map_injOn_iff (twoChart x y hxy) Prod.fst s)
      (map_injOn_iff (twoChart x y hxy) Prod.snd s))

variable [Fintype K]

theorem family_card (L : Type*) [Fintype L] (q : ℕ) :
    Fintype.card (Family L q) = ((Fintype.card L) ^ 2).choose q := by
  classical
  let e : Family L q ≃ ↥((Finset.univ : Finset (L × L)).powersetCard q) :=
    Equiv.subtypeEquivRight fun _ => by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_prod, pow_two]

theorem fixed_input_count (q : ℕ) (x : K) :
    (Finset.univ.filter fun s : Family K q => Good x s).card =
      (Fintype.card K).choose q * (Fintype.card K) ^ q := by
  classical
  let e := (filterEquiv (Good (q := q) x)).trans (oneFamilyChart (q := q) x)
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr e).trans (AffineMomentOne.card_goodOne K K q)

theorem fixed_pair_count (q : ℕ) (x y : K) (hxy : x ≠ y) :
    (Finset.univ.filter fun s : Family K q => Good x s ∧ Good y s).card =
      (Fintype.card K).choose q * (Fintype.card K).choose q * q.factorial := by
  classical
  let e := (filterEquiv fun s : Family K q => Good x s ∧ Good y s).trans
    (twoFamilyChart (q := q) x y hxy)
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h.trans (AffineMomentTwo.card_goodTwo (I := K) (J := K) q)

/-- The numerator for the mean number of good inputs under uniform sampling. -/
theorem first_moment_count (q : ℕ) :
    (∑ s : Family K q, AffineMomentDoubleCount.goodCount (Good (K := K) (q := q)) s) =
      Fintype.card K * ((Fintype.card K).choose q * (Fintype.card K) ^ q) := by
  exact AffineMomentDoubleCount.sum_goodCount (Good (K := K) (q := q)) _
    (fixed_input_count q)

/-- The numerator for the second factorial moment under uniform sampling. -/
theorem second_factorial_moment_count (q : ℕ) :
    (∑ s : Family K q, AffineMomentDoubleCount.goodCount (Good (K := K) (q := q)) s *
      (AffineMomentDoubleCount.goodCount (Good (K := K) (q := q)) s - 1)) =
        Fintype.card K * (Fintype.card K - 1) *
          ((Fintype.card K).choose q * (Fintype.card K).choose q * q.factorial) := by
  exact AffineMomentDoubleCount.sum_goodCount_mul_pred (Good (K := K) (q := q)) _
    (fixed_pair_count q)

end AffineMoments
