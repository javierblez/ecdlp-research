import Mathlib

open scoped BigOperators

namespace SumPath

def oddVal {p N : ℕ} (i : Fin N) : ZMod p := ((2*i.val+1 : ℕ) : ZMod p)

def pair {p N : ℕ} [Fact p.Prime] (g : ZMod p) (i : Fin N) : Finset (ZMod p) :=
  {oddVal i*(g/2), -(oddVal i*(g/2))}

def allPairs (p : ℕ) [Fact p.Prime] : Finset (Finset (ZMod p)) :=
  ((Finset.univ : Finset (ZMod p)).erase 0).image (fun x => ({x,-x} : Finset (ZMod p)))

def choices (N K : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard K

def Good {N : ℕ} (A : Finset (Fin N)) : Prop :=
  (∀ i ∈ A, i.val ≠ 0) ∧ (∀ i ∈ A, ∀ j ∈ A, i.val+1 ≠ j.val)

noncomputable instance goodDecidable {N : ℕ} (A : Finset (Fin N)) : Decidable (Good A) :=
  Classical.propDecidable _

end SumPath

namespace SumPath

variable {p N : ℕ} [Fact p.Prime]

private theorem cast_eq_of_small {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  simpa only [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] using
    congrArg (fun u : ZMod p => u.val) h

private theorem cast_complement (a : ℕ) (ha : a ≤ p) :
    ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
  simp only [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

private theorem pair_factor_ne (hp : p = 2*N+1) (hN : 0 < N)
    (g : ZMod p) (hg : g ≠ 0) : g / 2 ≠ 0 := by
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  exact div_ne_zero hg ht

private theorem odd_code_ne (hp : p = 2*N+1) (i : Fin N) : (oddVal i : ZMod p) ≠ 0 := by
  have hi := i.isLt
  have hb : 2*i.val+1 < p := by omega
  intro h
  have hx : (2*i.val+1 : ℕ) = 0 :=
    cast_eq_of_small (p := p) (a := 2*i.val+1) (b := 0) hb (by omega : 0 < p) (by simpa only [oddVal, Nat.cast_zero] using h)
  omega

/-- Different odd representatives never identify under a sign change. -/
theorem pair_inj (hp : p = 2*N+1) (hN : 0 < N) (g : ZMod p) (hg : g ≠ 0) :
    Function.Injective (pair g : Fin N → Finset (ZMod p)) := by
  intro i j h
  have hscale := pair_factor_ne hp hN g hg
  have hi : 2*i.val+1 < p := by have := i.isLt; omega
  have hj : 2*j.val+1 < p := by have := j.isLt; omega
  have hm : oddVal i * (g/2) ∈ pair g j := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with huv | hneg
  · have he : (oddVal i : ZMod p) = oddVal j := mul_right_cancel₀ hscale huv
    have hn := cast_eq_of_small hi hj he
    apply Fin.ext
    omega
  · have he' : oddVal i * (g/2) = -(oddVal j * (g/2)) := Finset.mem_singleton.mp hneg
    have he : (oddVal i : ZMod p) = -oddVal j := mul_right_cancel₀ hscale
      (by simpa only [neg_mul] using he')
    have hc := (cast_complement (p := p) (2*j.val+1) hj.le).symm
    have hn := cast_eq_of_small hi (by omega : p - (2*j.val+1) < p) (he.trans hc)
    omega

private theorem odd_rep_up_to_sign (hp : p = 2*N+1) (z : ZMod p) (hz : z ≠ 0) :
    ∃ i : Fin N, (oddVal i : ZMod p) = z ∨ (oddVal i : ZMod p) = -z := by
  have hlt : z.val < p := z.val_lt
  have hn : z.val ≠ 0 := by
    intro e
    apply hz
    exact (ZMod.natCast_zmod_val z).symm.trans (by simp [e])
  by_cases ho : z.val % 2 = 1
  · let i : Fin N := ⟨z.val / 2, by omega⟩
    have hx : 2*i.val+1 = z.val := by dsimp [i]; omega
    refine ⟨i, Or.inl ?_⟩
    exact (congrArg (fun v : ℕ => (v : ZMod p)) hx).trans (ZMod.natCast_zmod_val z)
  · let i : Fin N := ⟨(p-z.val) / 2, by omega⟩
    have hx : 2*i.val+1 = p-z.val := by dsimp [i]; omega
    refine ⟨i, Or.inr ?_⟩
    calc
      oddVal i = ((p-z.val : ℕ) : ZMod p) := congrArg (fun v : ℕ => (v : ZMod p)) hx
      _ = -(z.val : ZMod p) := cast_complement z.val hlt.le
      _ = -z := congrArg (fun v : ZMod p => -v) (ZMod.natCast_zmod_val z)

/-- The scaled odd representatives give every nonzero negation pair. -/
theorem pair_enum (hp : p = 2*N+1) (hN : 0 < N) (g : ZMod p) (hg : g ≠ 0) :
    (Finset.univ : Finset (Fin N)).image (pair g) = allPairs p := by
  classical
  have ht := pair_factor_ne hp hN g hg
  ext V
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_image.mpr
    exact ⟨oddVal i*(g/2), Finset.mem_erase.mpr
      ⟨mul_ne_zero (odd_code_ne hp i) ht, Finset.mem_univ _⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    let z := x / (g/2)
    have hz : z ≠ 0 := div_ne_zero hx0 ht
    have hmul : z*(g/2) = x := div_mul_cancel₀ x ht
    obtain ⟨i, hi⟩ := odd_rep_up_to_sign hp z hz
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    change ({oddVal i*(g/2), -(oddVal i*(g/2))} : Finset (ZMod p)) = {x, -x}
    rcases hi with hpos | hneg
    · rw [hpos, hmul]
    · rw [hneg, neg_mul, hmul, neg_neg, Finset.pair_comm]

end SumPath

namespace SumPath

variable {p N : ℕ} [Fact p.Prime]

/-- Natural representatives strictly below the modulus can be compared before reduction. -/
private theorem cast_eq_of_bounds (a b : ℕ) (ha : a < p) (hb : b < p) :
    (a : ZMod p) = (b : ZMod p) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg (fun z : ZMod p => z.val) h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  · intro h
    exact congrArg (fun n : ℕ => (n : ZMod p)) h

theorem edge_iff (hp : p = 2 * N + 1) (hN : 0 < N) (g : ZMod p) (hg : g ≠ 0)
    (i j : Fin N) :
    (∃ x ∈ pair g i, ∃ y ∈ pair g j, x + y = g) ↔
      ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  classical
  have hi := i.isLt
  have hj := j.isLt
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hbad : (2 : ℕ) = 0 :=
      (cast_eq_of_bounds (p := p) 2 0 (by omega) (by omega)).mp (by simpa using h)
    omega
  have hhalf : (2 : ZMod p) * (g / 2) = g := by
    field_simp [htwo]
  let V (t : Fin N) := oddVal t * (g / 2)
  have normal (t : Fin N) : V t = (t.val : ZMod p) * g + g / 2 := by
    dsimp only [V, oddVal]
    push_cast
    linear_combination (t.val : ZMod p) * hhalf
  have cancel {x y c : ZMod p} (h : x + y - g = c * g) :
      x + y = g ↔ c = 0 := by
    constructor
    · intro he
      have hz : c * g = 0 := by rw [← h, he, sub_self]
      exact (mul_eq_zero.mp hz).resolve_right hg
    · intro he
      apply sub_eq_zero.mp
      rw [h, he, zero_mul]
  have pp : V i + V j = g ↔ (i.val : ZMod p) + (j.val : ZMod p) = 0 := by
    apply cancel
    simp only [normal]
    linear_combination hhalf
  have pn : V i + -V j = g ↔ (i.val : ZMod p) - (j.val : ZMod p) - 1 = 0 := by
    apply cancel
    simp only [normal]
    ring
  have np : -V i + V j = g ↔ (j.val : ZMod p) - (i.val : ZMod p) - 1 = 0 := by
    apply cancel
    simp only [normal]
    ring
  have nn : -V i + -V j = g ↔ -((i.val : ZMod p) + (j.val : ZMod p) + 2) = 0 := by
    apply cancel
    simp only [normal]
    linear_combination -hhalf
  have loop : V i + V j = g ↔ i.val = 0 ∧ j.val = 0 := by
    rw [pp]
    constructor
    · intro h
      have hz : i.val + j.val = 0 :=
        (cast_eq_of_bounds (p := p) (i.val + j.val) 0 (by omega) (by omega)).mp
          (by simpa only [Nat.cast_add, Nat.cast_zero] using h)
      constructor <;> omega
    · rintro ⟨h, h'⟩
      simp [h, h']
  have step (a b : Fin N) :
      (a.val : ZMod p) - (b.val : ZMod p) - 1 = 0 ↔ b.val + 1 = a.val := by
    have hab := a.isLt
    have hbb := b.isLt
    have hf : (a.val : ZMod p) - (b.val : ZMod p) - 1 = 0 ↔
        (a.val : ZMod p) = ((b.val + 1 : ℕ) : ZMod p) := by
      push_cast
      constructor <;> intro h <;> linear_combination h
    rw [hf, cast_eq_of_bounds (p := p) a.val (b.val + 1) (by omega) (by omega)]
    exact eq_comm
  have noLast : ¬ (-V i + -V j = g) := by
    intro he
    have hn := nn.mp he
    have hz : ((i.val + j.val + 2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -hn
    have hbad : i.val + j.val + 2 = 0 :=
      (cast_eq_of_bounds (p := p) (i.val + j.val + 2) 0 (by omega) (by omega)).mp
        (by simpa only [Nat.cast_zero] using hz)
    omega
  have memV (x : ZMod p) (t : Fin N) : x ∈ pair g t ↔ x = V t ∨ x = -V t := by
    simp only [pair, V, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    rcases (memV x i).mp hx with hx₁ | hx₁ <;>
      rcases (memV y j).mp hy with hy₁ | hy₁ <;> rw [hx₁, hy₁] at he
    · exact Or.inl (loop.mp he)
    · exact Or.inr (Or.inr ((step i j).mp (pn.mp he)))
    · exact Or.inr (Or.inl ((step j i).mp (np.mp he)))
    · exact False.elim (noLast he)
  · rintro (h | h | h)
    · exact ⟨V i, (memV _ _).mpr (Or.inl rfl), V j, (memV _ _).mpr (Or.inl rfl), loop.mpr h⟩
    · exact ⟨-V i, (memV _ _).mpr (Or.inr rfl), V j, (memV _ _).mpr (Or.inl rfl),
        np.mpr ((step j i).mpr h)⟩
    · exact ⟨V i, (memV _ _).mpr (Or.inl rfl), -V j, (memV _ _).mpr (Or.inr rfl),
        pn.mpr ((step i j).mpr h)⟩

end SumPath

namespace SumPath

private noncomputable def gapSet {K M : ℕ} (f : Fin K ↪o Fin M) : Finset (Fin M) :=
  Finset.univ.image f

private theorem gapSet_mem {K M : ℕ} (f : Fin K ↪o Fin M) (i : Fin K) :
    f i ∈ gapSet f := Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem gapSet_choice {K M : ℕ} (f : Fin K ↪o Fin M) :
    gapSet f ∈ choices M K := by
  apply Finset.mem_powersetCard.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  simpa [gapSet, Finset.card_image_of_injective _ f.injective]

private noncomputable def gapEnum {K M : ℕ} (A : Finset (Fin M)) (h : A ∈ choices M K) :
    Fin K ↪o Fin M := A.orderEmbOfFin (Finset.mem_powersetCard.mp h).2

private theorem gapSet_enum {K M : ℕ} (A : Finset (Fin M)) (h : A ∈ choices M K) :
    gapSet (gapEnum A h) = A := A.image_orderEmbOfFin_univ _

private theorem gapEnum_set {K M : ℕ} (f : Fin K ↪o Fin M) (h : gapSet f ∈ choices M K) :
    gapEnum (gapSet f) h = f :=
  (Finset.orderEmbOfFin_unique' (Finset.mem_powersetCard.mp h).2 (gapSet_mem f)).symm

private noncomputable def gapSeqEquiv (M K : ℕ) :
    {A // A ∈ choices M K} ≃ (Fin K ↪o Fin M) where
  toFun A := gapEnum A.1 A.2
  invFun f := ⟨gapSet f, gapSet_choice f⟩
  left_inv A := Subtype.ext (gapSet_enum A.1 A.2)
  right_inv f := gapEnum_set f _

private def gapSpaced {K N : ℕ} (f : Fin K ↪o Fin N) : Prop :=
  (∀ i, 0 < (f i).val) ∧ (∀ i j, i < j → (f i).val + 2 ≤ (f j).val)

private theorem gapGood_iff {K N : ℕ} (f : Fin K ↪o Fin N) :
    Good (gapSet f) ↔ gapSpaced f := by
  constructor
  · intro h
    refine ⟨fun i => Nat.pos_of_ne_zero (h.1 _ (gapSet_mem f i)), ?_⟩
    intro i j hij
    have hlt : (f i).val < (f j).val := f.strictMono hij
    have hne := h.2 _ (gapSet_mem f i) _ (gapSet_mem f j)
    omega
  · rintro ⟨hp, hs⟩
    constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Nat.ne_of_gt (hp i)
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      rcases lt_trichotomy i j with hij | hij | hij
      · have := hs i j hij
        omega
      · subst j
        omega
      · have := hs j i hij
        omega

private noncomputable def gapGoodSeqEquiv (N K : ℕ) :
    {A // A ∈ (choices N K).filter (fun A => Good A)} ≃
      {f : Fin K ↪o Fin N // gapSpaced f} where
  toFun A := ⟨gapEnum A.1 (Finset.mem_filter.mp A.2).1,
    (gapGood_iff _).mp (by rw [gapSet_enum]; exact (Finset.mem_filter.mp A.2).2)⟩
  invFun f := ⟨gapSet f.1, Finset.mem_filter.mpr ⟨gapSet_choice _, (gapGood_iff _).mpr f.2⟩⟩
  left_inv A := Subtype.ext (gapSet_enum A.1 (Finset.mem_filter.mp A.2).1)
  right_inv f := Subtype.ext (gapEnum_set f.1 (gapSet_choice f.1))

/-- Sum the gaps between consecutive positions in the increasing enumeration. -/
private theorem gapGrowth {N K : ℕ} {f : Fin K ↪o Fin N} (h : gapSpaced f)
    (i j : Fin K) (hij : i.val ≤ j.val) :
    (f i).val + 2 * (j.val - i.val) ≤ (f j).val := by
  have aux (n : ℕ) : ∀ ht : i.val + n < K,
      (f i).val + 2 * n ≤ (f ⟨i.val + n, ht⟩).val := by
    induction n with
    | zero =>
      intro ht
      simpa
    | succ n ih =>
      intro ht
      have hprev : i.val + n < K := by omega
      have ha := ih hprev
      have hb := h.2 ⟨i.val + n, hprev⟩ ⟨i.val + (n+1), ht⟩
        (by change i.val + n < i.val + (n+1); omega)
      omega
  have he : i.val + (j.val-i.val) = j.val := by omega
  have ht : i.val + (j.val-i.val) < K := by rw [he]; exact j.isLt
  have hfin : (⟨i.val + (j.val-i.val),ht⟩ : Fin K) = j := Fin.ext he
  have hh := aux (j.val-i.val) ht
  rwa [hfin] at hh

private theorem gapLower {N K : ℕ} {f : Fin K ↪o Fin N} (h : gapSpaced f) (i : Fin K) :
    i.val + 1 ≤ (f i).val := by
  have hk : 0 < K := Nat.zero_lt_of_lt i.isLt
  let z : Fin K := ⟨0,hk⟩
  have hz : z.val = 0 := rfl
  have a := gapGrowth h z i (by omega)
  have b := h.1 z
  omega

private theorem gapUpper {N K : ℕ} {f : Fin K ↪o Fin N} (h : gapSpaced f) (i : Fin K) :
    (f i).val - (i.val + 1) < N - K := by
  have hi := i.isLt
  let z : Fin K := ⟨K-1, by omega⟩
  have hz : z.val = K-1 := rfl
  have a := gapGrowth h i z (by omega)
  have b := (f z).isLt
  have c := gapLower h i
  omega

/-- Remove the initial forbidden position and the compulsory gaps below each index. -/
private def gapShrink {N K : ℕ} (f : Fin K ↪o Fin N) (h : gapSpaced f) :
    Fin K ↪o Fin (N-K) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(f i).val - (i.val + 1), gapUpper h i⟩) (by
    intro i j hij
    have hij' : i.val < j.val := hij
    have a := gapGrowth h i j hij'.le
    have b := gapLower h i
    have c := gapLower h j
    change (f i).val - (i.val + 1) < (f j).val - (j.val + 1)
    omega)

private def gapExpand {N K : ℕ} (f : Fin K ↪o Fin (N-K)) : Fin K ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(f i).val + (i.val + 1), by
    have hi := i.isLt
    have hf := (f i).isLt
    omega⟩) (by
    intro i j hij
    have hi : i.val < j.val := hij
    have hf : (f i).val < (f j).val := f.strictMono hij
    change (f i).val + (i.val + 1) < (f j).val + (j.val + 1)
    omega)

private theorem gapExpand_spaced {N K : ℕ} (f : Fin K ↪o Fin (N-K)) :
    gapSpaced (gapExpand (N := N) f) := by
  constructor
  · intro i
    change 0 < (f i).val + (i.val + 1)
    omega
  · intro i j hij
    have hi : i.val < j.val := hij
    have hf : (f i).val < (f j).val := f.strictMono hij
    change (f i).val + (i.val + 1) + 2 ≤ (f j).val + (j.val + 1)
    omega

private def gapRemoveEquiv (N K : ℕ) :
    {f : Fin K ↪o Fin N // gapSpaced f} ≃ (Fin K ↪o Fin (N-K)) where
  toFun f := gapShrink f.1 f.2
  invFun f := ⟨gapExpand (N := N) f, gapExpand_spaced f⟩
  left_inv f := by
    apply Subtype.ext
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    change ((f.1 i).val - (i.val + 1)) + (i.val + 1) = (f.1 i).val
    exact Nat.sub_add_cancel (gapLower f.2 i)
  right_inv f := by
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    change ((f i).val + (i.val + 1)) - (i.val + 1) = (f i).val
    omega

theorem good_count (N K : ℕ) :
    ((choices N K).filter (fun A => Good A)).card = (N-K).choose K := by
  classical
  let e := ((gapGoodSeqEquiv N K).trans (gapRemoveEquiv N K)).trans
    (gapSeqEquiv (N-K) K).symm
  have hc : ((choices N K).filter (fun A => Good A)).card = (choices (N-K) K).card := by
    apply Finset.card_bij (fun a ha => (e ⟨a,ha⟩).1)
    · exact fun a ha => (e ⟨a,ha⟩).2
    · intro a ha b hb hab
      have he : e ⟨a,ha⟩ = e ⟨b,hb⟩ := Subtype.ext hab
      exact congrArg Subtype.val (e.injective he)
    · intro b hb
      exact ⟨(e.symm ⟨b,hb⟩).1, (e.symm ⟨b,hb⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)⟩
  simpa only [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hc

end SumPath

namespace SumPath

variable {p N : ℕ} [Fact p.Prime]

def families (p K : ℕ) [Fact p.Prime] : Finset (Finset (Finset (ZMod p))) :=
  (allPairs p).powersetCard K

def values (B : Finset (Finset (ZMod p))) : Finset (ZMod p) := B.biUnion id

def Hit (B : Finset (Finset (ZMod p))) (g : ZMod p) : Prop :=
  ∃ x ∈ values B, ∃ y ∈ values B, x+y=g

noncomputable instance hitDec (B : Finset (Finset (ZMod p))) (g : ZMod p) :
    Decidable (Hit B g) := Classical.propDecidable _

noncomputable def support (B : Finset (Finset (ZMod p))) : Finset (ZMod p) :=
  (Finset.univ.erase 0).filter (Hit B)

private theorem values_image (g x : ZMod p) (A : Finset (Fin N)) :
    x ∈ values (A.image (pair g)) ↔ ∃ i ∈ A, x ∈ pair g i := by
  classical
  constructor
  · intro hx
    obtain ⟨C,hC,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨i,hi,hx'⟩
  · rintro ⟨i,hi,hx⟩
    exact Finset.mem_biUnion.mpr ⟨pair g i, Finset.mem_image_of_mem _ hi, hx⟩

theorem avoids_iff_good (hp : p=2*N+1) (hN : 0<N) (g : ZMod p) (hg : g≠0)
    (A : Finset (Fin N)) : ¬Hit (A.image (pair g)) g ↔ Good A := by
  classical
  constructor
  · intro havoid
    have barred (i j : Fin N) (hi : i ∈ A) (hj : j ∈ A) :
        ¬((i.val=0 ∧ j.val=0) ∨ i.val+1=j.val ∨ j.val+1=i.val) := by
      intro hedge
      obtain ⟨x,hx,y,hy,hs⟩ := (edge_iff hp hN g hg i j).mpr hedge
      exact havoid ⟨x,(values_image g x A).mpr ⟨i,hi,hx⟩,
        y,(values_image g y A).mpr ⟨j,hj,hy⟩,hs⟩
    exact ⟨fun i hi h => barred i i hi hi (Or.inl ⟨h,h⟩),
      fun i hi j hj h => barred i j hi hj (Or.inr (Or.inl h))⟩
  · rintro ⟨hfirst,hstep⟩ ⟨x,hx,y,hy,hs⟩
    obtain ⟨i,hi,hix⟩ := (values_image g x A).mp hx
    obtain ⟨j,hj,hjy⟩ := (values_image g y A).mp hy
    rcases (edge_iff hp hN g hg i j).mp ⟨x,hix,y,hjy,hs⟩ with h | h | h
    · exact hfirst i hi h.1
    · exact hstep i hi j hj h
    · exact hstep j hj i hi h

private theorem families_image (hp : p=2*N+1) (hN : 0<N) (g : ZMod p) (hg : g≠0) (K : ℕ) :
    families p K = (choices N K).image (fun A => A.image (pair g)) := by
  classical
  have hen := pair_enum hp hN g hg
  have hinj := pair_inj hp hN g hg
  ext B
  constructor
  · intro hB
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hB
    let A := (Finset.univ : Finset (Fin N)).filter fun i => pair g i ∈ B
    have heq : A.image (pair g) = B := by
      ext C
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hi).2
      · intro h
        have hm : C ∈ (Finset.univ : Finset (Fin N)).image (pair g) := hen.symm ▸ hsub h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hcardA : A.card = K := by
      rw [← Finset.card_image_of_injective A hinj, heq, hcard]
    exact Finset.mem_image.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcardA⟩, heq⟩
  · intro h
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hA
    apply Finset.mem_powersetCard.mpr
    exact ⟨hen ▸ Finset.image_subset_image hsub, (Finset.card_image_of_injective A hinj).trans hcard⟩

theorem family_count (hp : p=2*N+1) (hN : 0<N) (K : ℕ) :
    (families p K).card = N.choose K := by
  classical
  have hg : (1 : ZMod p) ≠ 0 := one_ne_zero
  rw [families_image hp hN 1 hg K,
    Finset.card_image_of_injective _ (Finset.image_injective (pair_inj hp hN 1 hg))]
  simp [choices, Finset.card_powersetCard]

theorem fixed_avoidance (hp : p=2*N+1) (hN : 0<N) (K : ℕ) (g : ZMod p) (hg : g≠0) :
    ((families p K).filter (fun B => ¬Hit B g)).card = (N-K).choose K := by
  classical
  have heq : (families p K).filter (fun B => ¬Hit B g) =
      ((choices N K).filter Good).image (fun A => A.image (pair g)) := by
    ext B
    constructor
    · intro hB
      obtain ⟨hB,havoid⟩ := Finset.mem_filter.mp hB
      rw [families_image hp hN g hg K] at hB
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
        ⟨hA,(avoids_iff_good hp hN g hg A).mp havoid⟩,rfl⟩
    · intro hB
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hA,hgood⟩ := Finset.mem_filter.mp hA
      apply Finset.mem_filter.mpr
      refine ⟨?_,(avoids_iff_good hp hN g hg A).mpr hgood⟩
      rw [families_image hp hN g hg K]
      exact Finset.mem_image_of_mem _ hA
  rw [heq,Finset.card_image_of_injective _ (Finset.image_injective (pair_inj hp hN g hg))]
  exact good_count N K

/-- Summing support over all equally likely families gives the integer numerator of the mean. -/
theorem total_nonzero_support (hp : p=2*N+1) (hN : 0<N) (K : ℕ) :
    (∑ B ∈ families p K, (support B).card) =
      (p-1) * (N.choose K - (N-K).choose K) := by
  classical
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  have hd : D.card = p-1 := by simp [D, ZMod.card]
  have num (g : ZMod p) (hg : g ∈ D) :
      ((families p K).filter (fun B => Hit B g)).card = N.choose K - (N-K).choose K := by
    have h := Finset.card_filter_add_card_filter_not (s := families p K) (fun B => Hit B g)
    have htarget := fixed_avoidance hp hN K g (Finset.mem_erase.mp hg).1
    rw [family_count hp hN K] at h
    omega
  calc
    _ = ∑ g ∈ D, ((families p K).filter fun B => Hit B g).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := families p K) (t := D) Hit
    _ = ∑ _g ∈ D, (N.choose K - (N-K).choose K) := Finset.sum_congr rfl num
    _ = _ := by simp [hd]

end SumPath

namespace SumPath

/-- State both integer counts in the original prime-modulus parameterization. -/
theorem counts_for_prime {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (K : ℕ) :
    (families p K).card = ((p-1)/2).choose K ∧
    (∀ g : ZMod p, g ≠ 0 →
      ((families p K).filter (fun B => ¬Hit B g)).card = ((p-1)/2-K).choose K) ∧
    (∑ B ∈ families p K, (support B).card) =
      (p-1) * (((p-1)/2).choose K - ((p-1)/2-K).choose K) := by
  have hprime : Nat.Prime p := Fact.out
  have heq : p = 2*((p-1)/2)+1 := by
    rcases hprime.eq_two_or_odd with h | h <;> omega
  have hN : 0 < (p-1)/2 := by omega
  exact ⟨family_count heq hN K, fun g hg => fixed_avoidance heq hN K g hg,
    total_nonzero_support heq hN K⟩

end SumPath
