import Mathlib.Tactic

namespace ECDLP
namespace ShoupCDH

noncomputable section
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Vanishing set of a nonzero affine linear form `a + b*x + c*y` on `F × F`. -/
def linZero (a b c : F) : Finset (F × F) :=
  Finset.univ.filter (fun p : F × F => a + b * p.1 + c * p.2 = 0)

lemma linZero_card_le (a b c : F) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (linZero a b c).card ≤ Fintype.card F := by
  classical
  by_cases hb : b = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc
      have ha : a ≠ 0 := by tauto
      have hempty : linZero a 0 0 = ∅ := by
        ext p
        simp [linZero, ha]
      rw [hempty]
      simp
    · have hinj : Set.InjOn (fun p : F × F => p.1)
          ↑(linZero a 0 c) := by
        intro p hp q hq hpq
        simp only [linZero, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp hq
        have hpq' : p.1 = q.1 := hpq
        apply Prod.ext
        · exact hpq'
        · have hsub : c * (p.2 - q.2) = 0 := by
            rw [← hpq'] at hq
            linear_combination hp - hq
          rcases mul_eq_zero.mp hsub with hc0 | hzero
          · exact absurd hc0 hc
          · exact sub_eq_zero.mp hzero
      have hmaps : Set.MapsTo (fun p : F × F => p.1)
          ↑(linZero a 0 c) ↑(Finset.univ : Finset F) := by
        intro p hp
        simp
      have hcard := Finset.card_le_card_of_injOn
        (fun p : F × F => p.1) hmaps hinj
      simpa [Finset.card_univ] using hcard
  · have hinj : Set.InjOn (fun p : F × F => p.2)
        ↑(linZero a b c) := by
      intro p hp q hq hpq
      simp only [linZero, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp hq
      have hpq' : p.2 = q.2 := hpq
      apply Prod.ext
      · have hsub : b * (p.1 - q.1) = 0 := by
          rw [← hpq'] at hq
          linear_combination hp - hq
        rcases mul_eq_zero.mp hsub with hb0 | hzero
        · exact absurd hb0 hb
        · exact sub_eq_zero.mp hzero
      · exact hpq'
    have hmaps : Set.MapsTo (fun p : F × F => p.2)
        ↑(linZero a b c) ↑(Finset.univ : Finset F) := by
      intro p hp
      simp
    have hcard := Finset.card_le_card_of_injOn
      (fun p : F × F => p.2) hmaps hinj
    simpa [Finset.card_univ] using hcard

/-- (1) Linear pair-collision bound: distinct linear triples collide on at most `r = |F|` pairs. -/
theorem linear_pair_collision_bound
    (a1 b1 c1 a2 b2 c2 : F)
    (hne : (a1, b1, c1) ≠ (a2, b2, c2)) :
    (Finset.univ.filter (fun p : F × F =>
      a1 + b1 * p.1 + c1 * p.2 = a2 + b2 * p.1 + c2 * p.2)).card
      ≤ Fintype.card F := by
  classical
  have hnon : (a1 - a2) ≠ 0 ∨ (b1 - b2) ≠ 0 ∨ (c1 - c2) ≠ 0 := by
    by_contra hzero
    have ha : a1 - a2 = 0 := by
      by_contra h
      exact hzero (Or.inl h)
    have hb : b1 - b2 = 0 := by
      by_contra h
      exact hzero (Or.inr (Or.inl h))
    have hc : c1 - c2 = 0 := by
      by_contra h
      exact hzero (Or.inr (Or.inr h))
    apply hne
    have h1 : a1 = a2 := sub_eq_zero.mp ha
    have h2 : b1 = b2 := sub_eq_zero.mp hb
    have h3 : c1 = c2 := sub_eq_zero.mp hc
    simp [h1, h2, h3]
  have hset : (Finset.univ.filter (fun p : F × F =>
      a1 + b1 * p.1 + c1 * p.2 = a2 + b2 * p.1 + c2 * p.2))
      = linZero (a1 - a2) (b1 - b2) (c1 - c2) := by
    ext p
    simp only [linZero, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact linZero_card_le (a1 - a2) (b1 - b2) (c1 - c2) hnon

/-- Winning set of the CDH bilinear equation `x*y = a + b*x + c*y`. -/
def cdhWin (a b c : F) : Finset (F × F) :=
  Finset.univ.filter (fun p : F × F => p.1 * p.2 = a + b * p.1 + c * p.2)

/-- (2) Bilinear CDH winning-root bound: at most `2r - 1` pairs. -/
theorem bilinear_cdh_bound (a b c : F) :
    (cdhWin a b c).card ≤ 2 * Fintype.card F - 1 := by
  classical
  let r := Fintype.card F
  let W := cdhWin a b c
  change W.card ≤ 2 * Fintype.card F - 1
  have hr : 1 ≤ r := by
    have hpos : 0 < r := Fintype.card_pos
    omega
  by_cases hprod : a + b * c = 0
  · -- Product factorization case: (x-c)(y-b)=0.
    have hsplit : W = (W.filter (fun p : F × F => p.1 = c)) ∪
        (W.filter (fun p : F × F => p.1 ≠ c)) := by
      ext p
      by_cases hx : p.1 = c <;> simp [hx]
    rw [hsplit]
    have hA : (W.filter (fun p : F × F => p.1 = c)).card ≤ r := by
      let A := W.filter (fun p : F × F => p.1 = c)
      have hinj : Set.InjOn (fun p : F × F => p.2) ↑A := by
        intro p hp q hq hpq
        simp only [A, W, cdhWin, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp hq
        have hp1 : p.1 = c := hp.2
        have hq1 : q.1 = c := hq.2
        apply Prod.ext
        · rw [hp1, hq1]
        · exact hpq
      have hmaps : Set.MapsTo (fun p : F × F => p.2) ↑A
          ↑(Finset.univ : Finset F) := by
        intro p hp
        simp
      have hcard := Finset.card_le_card_of_injOn
        (fun p : F × F => p.2) hmaps hinj
      simpa [A, Finset.card_univ, r] using hcard
    have hB : (W.filter (fun p : F × F => p.1 ≠ c)).card ≤ r - 1 := by
      let B := W.filter (fun p : F × F => p.1 ≠ c)
      have hyb : ∀ p ∈ W, p.1 ≠ c → p.2 = b := by
        intro p hpW hpne
        have hp : p ∈ B := by
          simp [B, hpW, hpne]
        simp only [B, W, cdhWin, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        have heq : p.1 * p.2 = a + b * p.1 + c * p.2 := hp.1
        have hfac : (p.1 - c) * (p.2 - b) = 0 := by
          linear_combination heq + hprod
        rcases mul_eq_zero.mp hfac with hx | hy
        · exact absurd (sub_eq_zero.mp hx) hpne
        · exact sub_eq_zero.mp hy
      have hinj : Set.InjOn (fun p : F × F => p.1) ↑B := by
        intro p hp q hq hpq
        simp only [B, Finset.mem_coe, Finset.mem_filter] at hp hq
        have hp1 : p.1 = q.1 := hpq
        have hp2 : p.2 = b := hyb p hp.1 hp.2
        have hq2 : q.2 = b := hyb q hq.1 hq.2
        exact Prod.ext hp1 (hp2.trans hq2.symm)
      have hmaps : Set.MapsTo (fun p : F × F => p.1) ↑B
          ↑(Finset.univ.erase c) := by
        intro p hp
        simp only [B, Finset.mem_coe, Finset.mem_filter] at hp
        simp [hp.2]
      have hcard := Finset.card_le_card_of_injOn
        (fun p : F × F => p.1) hmaps hinj
      have herase : (Finset.univ.erase c : Finset F).card = r - 1 := by
        simp [r]
      simpa [B, herase] using hcard
    have hunion := Finset.card_union_le
      (W.filter (fun p : F × F => p.1 = c))
      (W.filter (fun p : F × F => p.1 ≠ c))
    have hsum : (W.filter (fun p : F × F => p.1 = c)).card +
        (W.filter (fun p : F × F => p.1 ≠ c)).card ≤ r + (r - 1) :=
      Nat.add_le_add hA hB
    have htar : r + (r - 1) = 2 * r - 1 := by omega
    exact le_trans hunion (by omega)
  · -- Nonzero product case: inject by x-coordinate, at most r ≤ 2r-1.
    have hxc : ∀ p ∈ W, p.1 ≠ c := by
      intro p hp hp1
      simp only [W, cdhWin, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      have : a + b * c = 0 := by
        rw [hp1] at hp
        have hEq : (a + b * c) + c * p.2 = 0 + c * p.2 := by
          rw [zero_add]
          exact hp.symm
        exact add_right_cancel hEq
      exact hprod this
    have hinj : Set.InjOn (fun p : F × F => p.1) ↑W := by
      intro p hp q hq hpq
      have hpW : p ∈ W := hp
      simp only [W, cdhWin, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp hq
      have hp1 : p.1 = q.1 := hpq
      apply Prod.ext
      · exact hp1
      · have hdiff : (p.1 - c) * (p.2 - q.2) = 0 := by
          rw [hp1] at hp
          have hgoal : (q.1 - c) * (p.2 - q.2) = 0 := by
            linear_combination hp - hq
          simpa [hp1] using hgoal
        rcases mul_eq_zero.mp hdiff with hx | hy
        · exact absurd (sub_eq_zero.mp hx) (hxc p hpW)
        · exact sub_eq_zero.mp hy
    have hmaps : Set.MapsTo (fun p : F × F => p.1) ↑W
        ↑(Finset.univ : Finset F) := by
      intro p hp
      simp
    have hcard := Finset.card_le_card_of_injOn
      (fun p : F × F => p.1) hmaps hinj
    have hcard' : W.card ≤ r := by
      simpa [W, Finset.card_univ, r] using hcard
    omega

/-- Ordered pairs of query indices `i < j`. -/
def ltPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  ((Finset.univ : Finset (Fin m)) ×ˢ
    (Finset.univ : Finset (Fin m))).filter (fun p => p.1 < p.2)

lemma ltPairs_card (m : ℕ) : (ltPairs m).card = Nat.choose m 2 := by
  simpa [ltPairs] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m))))

lemma two_mul_ltPairs_card (m : ℕ) :
    2 * (ltPairs m).card = m * (m - 1) := by
  rw [ltPairs_card, Nat.choose_two_right]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)

/-- Linear form evaluated at a triple of coefficients and a point `(x,y)`. -/
def linEval (L : F × F × F) (p : F × F) : F :=
  L.1 + L.2.1 * p.1 + L.2.2 * p.2

/-- Pairwise collision set for distinct query triples; empty when equal. -/
def collSet (L : Fin m → F × F × F) (i j : Fin m) : Finset (F × F) :=
  if L i = L j then ∅ else
    Finset.univ.filter (fun p : F × F => linEval (L i) p = linEval (L j) p)

lemma collSet_card_le (L : Fin m → F × F × F) (i j : Fin m) :
    (collSet L i j).card ≤ Fintype.card F := by
  classical
  unfold collSet
  by_cases h : L i = L j
  · simp [h]
  · simp only [h, ite_false]
    have hne : ((L i).1, (L i).2.1, (L i).2.2) ≠
        ((L j).1, (L j).2.1, (L j).2.2) := by
      intro htr
      apply h
      ext <;> simp_all
    have hb := linear_pair_collision_bound (L i).1 (L i).2.1 (L i).2.2
        (L j).1 (L j).2.1 (L j).2.2 hne
    convert hb using 2
    ext p
    rfl

/-- Union of all nontrivial pairwise query collision sets. -/
def collUnion (L : Fin m → F × F × F) : Finset (F × F) :=
  (ltPairs m).biUnion (fun ij => collSet L ij.1 ij.2)

/-- Union of all winning sets `W(L_i)`. -/
def winUnion (L : Fin m → F × F × F) : Finset (F × F) :=
  (Finset.univ : Finset (Fin m)).biUnion
    (fun i => cdhWin (L i).1 (L i).2.1 (L i).2.2)

/-- Bad set `B(L)` from the GGM union bound. -/
def badSet (L : Fin m → F × F × F) : Finset (F × F) :=
  collUnion L ∪ winUnion L

lemma collUnion_card_le (L : Fin m → F × F × F) :
    (collUnion L).card ≤ (ltPairs m).card * Fintype.card F := by
  classical
  unfold collUnion
  have h1 := Finset.card_biUnion_le
    (s := ltPairs m) (t := fun ij : Fin m × Fin m => collSet L ij.1 ij.2)
  have h2 : ∑ ij ∈ ltPairs m, (collSet L ij.1 ij.2).card ≤
      ∑ _ij ∈ ltPairs m, Fintype.card F :=
    Finset.sum_le_sum (fun ij _hij => collSet_card_le L ij.1 ij.2)
  have h3 : (∑ _ij ∈ ltPairs m, Fintype.card F) =
      (ltPairs m).card * Fintype.card F := by
    simp [Finset.sum_const]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

lemma winUnion_card_le (L : Fin m → F × F × F) :
    (winUnion L).card ≤ m * (2 * Fintype.card F - 1) := by
  classical
  unfold winUnion
  have h1 := Finset.card_biUnion_le
    (s := (Finset.univ : Finset (Fin m)))
    (t := fun i => cdhWin (L i).1 (L i).2.1 (L i).2.2)
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin m)),
        (cdhWin (L i).1 (L i).2.1 (L i).2.2).card ≤
      ∑ _i ∈ (Finset.univ : Finset (Fin m)),
        (2 * Fintype.card F - 1) := by
    refine Finset.sum_le_sum ?_
    intro i _hi
    exact bilinear_cdh_bound (L i).1 (L i).2.1 (L i).2.2
  have h3 : (∑ _i ∈ (Finset.univ : Finset (Fin m)),
        (2 * Fintype.card F - 1)) = m * (2 * Fintype.card F - 1) := by
    simp [Finset.sum_const]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- (3) Union bound over `m` queries: `2|B(L)| ≤ m(m-1)r + 2m(2r-1) ≤ m(m+3)r`. -/
theorem ggm_union_bound (m : ℕ) (L : Fin m → F × F × F) :
    2 * (badSet L).card ≤
        m * (m - 1) * Fintype.card F +
          2 * m * (2 * Fintype.card F - 1) ∧
      2 * (badSet L).card ≤ m * (m + 3) * Fintype.card F := by
  classical
  let r := Fintype.card F
  have hbad : (badSet L).card ≤
      (collUnion L).card + (winUnion L).card := by
    unfold badSet
    exact Finset.card_union_le _ _
  have hcoll := collUnion_card_le L
  have hwin := winUnion_card_le L
  have hsum : (collUnion L).card + (winUnion L).card ≤
      (ltPairs m).card * r + m * (2 * r - 1) :=
    Nat.add_le_add hcoll hwin
  have hcard : (badSet L).card ≤
      (ltPairs m).card * r + m * (2 * r - 1) :=
    le_trans hbad (le_trans hsum (le_of_eq rfl))
  have h2 : 2 * (badSet L).card ≤
      2 * ((ltPairs m).card * r + m * (2 * r - 1)) :=
    Nat.mul_le_mul_left 2 hcard
  have hfirst : 2 * (badSet L).card ≤
      m * (m - 1) * r + 2 * m * (2 * r - 1) := by
    have hP := two_mul_ltPairs_card m
    calc
      2 * (badSet L).card
          ≤ 2 * ((ltPairs m).card * r + m * (2 * r - 1)) := h2
      _ = (2 * (ltPairs m).card) * r + 2 * m * (2 * r - 1) := by ring
      _ = m * (m - 1) * r + 2 * m * (2 * r - 1) := by rw [hP]
  have hsecond : 2 * (badSet L).card ≤ m * (m + 3) * r := by
    refine le_trans hfirst ?_
    have hExp : m * (m + 3) * r =
        m * (m - 1) * r + 4 * m * r := by
      by_cases hm : m = 0
      · subst m
        simp
      · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        have hcoef : m * (m + 3) = m * (m - 1) + 4 * m := by
          calc
            m * (m + 3) = m * ((m - 1 + 1) + 3) := by rw [hm1]
            _ = m * (m - 1) + 4 * m := by ring
        rw [hcoef]
        ring
    have hsub : 2 * m * (2 * r - 1) ≤ 4 * m * r := by
      have hle : 2 * r - 1 ≤ 2 * r := by omega
      have := Nat.mul_le_mul_left (2 * m) hle
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    rw [hExp]
    exact Nat.add_le_add_left hsub (m * (m - 1) * r)
  exact ⟨hfirst, hsecond⟩

/-- (4) Query complexity lower bound at success fraction `1/2`. -/
theorem query_lower_bound (m : ℕ) (L : Fin m → F × F × F)
    (hsucc : Fintype.card F * Fintype.card F ≤ 2 * (badSet L).card) :
    m * (m + 3) ≥ Fintype.card F := by
  classical
  let r := Fintype.card F
  have hrpos : 0 < r := Fintype.card_pos
  have hbound := (ggm_union_bound m L).2
  have hchain : r * r ≤ m * (m + 3) * r := le_trans hsucc hbound
  have hchain' : r * r ≤ (m * (m + 3)) * r := by
    simpa [Nat.mul_assoc] using hchain
  exact Nat.le_of_mul_le_mul_right hchain' hrpos

/-- (4') General fraction query lower bound. -/
theorem query_lower_bound_fraction (m p q : ℕ) (L : Fin m → F × F × F)
    (_hp : 0 < p) (_hq : 0 < q)
    (hsucc : p * (Fintype.card F * Fintype.card F) ≤
      q * (badSet L).card) :
    q * m * (m + 3) ≥ 2 * p * Fintype.card F := by
  classical
  let r := Fintype.card F
  have hrpos : 0 < r := Fintype.card_pos
  have hbound := (ggm_union_bound m L).2
  have hleft : 2 * (p * (r * r)) ≤ 2 * (q * (badSet L).card) :=
    Nat.mul_le_mul_left 2 hsucc
  have hright : 2 * (q * (badSet L).card) ≤ q * (m * (m + 3) * r) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      (Nat.mul_le_mul_left q hbound)
  have hmid : 2 * p * r * r ≤ (q * m * (m + 3)) * r := by
    have hchain : (2 * p * r) * r ≤ (q * m * (m + 3)) * r := by
      calc
        (2 * p * r) * r = 2 * (p * (r * r)) := by ring
        _ ≤ 2 * (q * (badSet L).card) := hleft
        _ ≤ q * (m * (m + 3) * r) := hright
        _ = (q * m * (m + 3)) * r := by ring
    exact hchain
  have hcancel := Nat.le_of_mul_le_mul_right hmid hrpos
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hcancel

end
end ShoupCDH
end ECDLP
