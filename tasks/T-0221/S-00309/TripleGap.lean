import Mathlib

open scoped BigOperators

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def sumFiber (A : Finset G) (g : G) : Finset (G × G) :=
  (A.product A).filter fun u => u.1 + u.2 = g

def diffFiber (A : Finset G) (g : G) : Finset (G × G) :=
  (A.product A).filter fun u => u.1 - u.2 = g

def sumRep (A : Finset G) (g : G) : ℕ := (sumFiber A g).card

def diffRep (A : Finset G) (g : G) : ℕ := (diffFiber A g).card

def energy (A : Finset G) : ℕ := ∑ g : G, (sumRep A g)^2

def triples (A : Finset G) : ℕ :=
  ((A.product (A.product A)).filter fun u => u.1 + u.2.1 + u.2.2 ∈ A).card

def negSet (A : Finset G) : Finset G := A.image fun a => -a

end TripleGap

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def equalPairs {α : Type*} (P : Finset α) (f : α → G) : Finset (α × α) :=
  (P.product P).filter fun z => f z.1 = f z.2

private theorem mem_dot_product {α β : Type*} (s : Finset α) (t : Finset β) (z : α × β) :
    z ∈ s.product t ↔ z.1 ∈ s ∧ z.2 ∈ t :=
  Finset.mem_product

/-- Count pairs with equal images by their common image. -/
private theorem sum_square_fibers {α : Type*} (P : Finset α) (f : α → G) :
    (∑ g : G, (P.filter (fun a => f a = g)).card ^ 2) = (equalPairs P f).card := by
  have slice (g : G) :
      (equalPairs P f).filter (fun z => f z.1 = g) =
        (P.filter (fun a => f a = g)).product (P.filter (fun a => f a = g)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hQ, hleft⟩ := Finset.mem_filter.mp hz
      obtain ⟨hab, heq⟩ := Finset.mem_filter.mp hQ
      obtain ⟨ha, hb⟩ := (mem_dot_product _ _ _).mp hab
      exact (mem_dot_product _ _ _).mpr
        ⟨Finset.mem_filter.mpr ⟨ha, hleft⟩, Finset.mem_filter.mpr ⟨hb, heq.symm.trans hleft⟩⟩
    · intro hz
      obtain ⟨ha, hb⟩ := (mem_dot_product _ _ _).mp hz
      obtain ⟨haP, haG⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbP, hbG⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_dot_product _ _ _).mpr ⟨haP, hbP⟩, haG.trans hbG.symm⟩, haG⟩
  calc
    (∑ g : G, (P.filter (fun a => f a = g)).card ^ 2) =
        ∑ g : G, ((equalPairs P f).filter (fun z => f z.1 = g)).card := by
      apply Finset.sum_congr rfl
      intro g _
      let B := P.filter (fun a => f a = g)
      calc
        B.card ^ 2 = B.card * B.card := pow_two _
        _ = (B.product B).card := (Finset.card_product B B).symm
        _ = ((equalPairs P f).filter (fun z => f z.1 = g)).card :=
          congrArg Finset.card (slice g).symm
    _ = (equalPairs P f).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter (equalPairs P f)
        (Finset.univ : Finset G) (fun z => f z.1))

/-- Exchange the two second coordinates, with the same map as inverse. -/
private def swapSecond (z : (G × G) × (G × G)) : (G × G) × (G × G) :=
  ((z.1.1, z.2.2), (z.2.1, z.1.2))

private theorem swapSecond_twice (z : (G × G) × (G × G)) : swapSecond (swapSecond z) = z := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

private theorem reroute (a b c d : G) : a - b = c - d ↔ a + d = c + b := by
  constructor
  · intro h
    calc
      a + d = (a - b) + (b + d) := by abel
      _ = (c - d) + (b + d) := by rw [h]
      _ = c + b := by abel
  · intro h
    calc
      a - b = (a + d) - (b + d) := by abel
      _ = (c + b) - (b + d) := by rw [h]
      _ = c - d := by abel

theorem sum_diff_sq (A : Finset G) : (∑ g : G, (diffRep A g)^2) = energy A := by
  let P := A.product A
  let subValue (u : G × G) := u.1 - u.2
  let addValue (u : G × G) := u.1 + u.2
  have transfer (z : (G × G) × (G × G)) :
      z ∈ equalPairs P subValue ↔ swapSecond z ∈ equalPairs P addValue := by
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [equalPairs, Finset.mem_filter, mem_dot_product, swapSecond,
      P, subValue, addValue, reroute] <;> tauto
  have equicard : (equalPairs P subValue).card = (equalPairs P addValue).card := by
    apply Finset.card_nbij' swapSecond swapSecond
    · intro z hz
      exact (transfer z).mp hz
    · intro z hz
      apply (transfer (swapSecond z)).mpr
      change z ∈ equalPairs P addValue at hz
      rw [swapSecond_twice]
      exact hz
    · intro z _
      exact swapSecond_twice z
    · intro z _
      exact swapSecond_twice z
  calc
    (∑ g : G, (diffRep A g)^2) = (equalPairs P subValue).card := sum_square_fibers P subValue
    _ = (equalPairs P addValue).card := equicard
    _ = energy A := (sum_square_fibers P addValue).symm

end TripleGap

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- In the fiber of the partial sum, record the ordered pairs
    (a,b) and (a+b+c,c). Their sum and difference both equal g. -/
private theorem partial_sum_count (A : Finset G) (g : G) :
    ((((A.product (A.product A)).filter (fun u => u.1 + u.2.1 + u.2.2 ∈ A)).filter
      (fun u => u.1 + u.2.1 = g))).card = sumRep A g * diffRep A g := by
  change _ = (sumFiber A g).card * (diffFiber A g).card
  rw [← Finset.card_product]
  apply Finset.card_bij (fun u _ => ((u.1,u.2.1),(u.1+u.2.1+u.2.2,u.2.2)))
  · rintro ⟨a,b,c⟩ hu
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp hu
    obtain ⟨hm,hret⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp hm
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hg⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hret,hc⟩,?_⟩⟩
    change (a+b+c)-c = g
    simpa only [add_sub_cancel_right] using hg
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ heq
    have ha : a = d := congrArg (fun u : (G×G)×(G×G) => u.1.1) heq
    have hb : b = e := congrArg (fun u : (G×G)×(G×G) => u.1.2) heq
    have hc : c = f := congrArg (fun u : (G×G)×(G×G) => u.2.2) heq
    simp [ha,hb,hc]
  · rintro ⟨⟨a,b⟩,⟨z,c⟩⟩ hu
    obtain ⟨hs,hd⟩ := Finset.mem_product.mp hu
    obtain ⟨hab,hg⟩ := Finset.mem_filter.mp hs
    obtain ⟨hzc,hzg⟩ := Finset.mem_filter.mp hd
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hz,hc⟩ := Finset.mem_product.mp hzc
    change a+b = g at hg
    change z-c = g at hzg
    have hret : a+b+c = z := by rw [hg]; exact (sub_eq_iff_eq_add.mp hzg).symm
    refine ⟨(a,b,c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hb,hc⟩⟩,?_⟩,hg⟩,?_⟩
    · change a+b+c ∈ A
      rwa [hret]
    · change ((a,b),(a+b+c,c)) = ((a,b),(z,c))
      rw [hret]

theorem triples_count (A : Finset G) : triples A = ∑ g : G, sumRep A g * diffRep A g := by
  let T : Finset (G × (G × G)) := (A.product (A.product A)).filter (fun u => u.1 + u.2.1 + u.2.2 ∈ A)
  calc
    triples A = ∑ g : G, (T.filter (fun u => u.1 + u.2.1 = g)).card :=
      Finset.card_eq_sum_card_fiberwise (s := T) (t := (Finset.univ : Finset G))
        (f := fun u : G × (G × G) => u.1 + u.2.1) (fun _ _ => Finset.mem_univ _)
    _ = ∑ g : G, sumRep A g * diffRep A g :=
      Finset.sum_congr rfl (fun g _ => partial_sum_count A g)

end TripleGap

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem mem_neg_image {A : Finset G} {x : G} : x ∈ negSet A ↔ -x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [neg_neg] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩

private theorem zero_sum_partner {x y : G} (h : x + y = 0) : -x = y := by
  calc
    -x = -x + (x+y) := by rw [h, add_zero]
    _ = y := by abel

/-- Zero differences correspond to ordered diagonal pairs. -/
theorem diff_zero (A : Finset G) : diffRep A 0 = A.card := by
  classical
  change (diffFiber A (0 : G)).card = A.card
  apply Finset.card_nbij' (fun u : G × G => u.1) (fun x : G => (x,x))
  · intro u hu
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hx⟩, sub_self x⟩
  · rintro ⟨x,y⟩ hu
    have he : x - y = 0 := (Finset.mem_filter.mp hu).2
    have hxy : x = y := sub_eq_zero.mp he
    simp [hxy]
  · intro x _
    rfl

/-- A zero-sum pair is determined by the first entry and exists precisely when its negative belongs. -/
theorem sum_zero (A : Finset G) : sumRep A 0 = (A ∩ negSet A).card := by
  classical
  change (sumFiber A (0 : G)).card = (A ∩ negSet A).card
  apply Finset.card_nbij' (fun u : G × G => u.1) (fun x : G => (x,-x))
  · rintro ⟨x,y⟩ hu
    have hm : x ∈ A ∧ y ∈ A := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have he : x + y = 0 := (Finset.mem_filter.mp hu).2
    exact Finset.mem_inter.mpr ⟨hm.1, mem_neg_image.mpr (by rw [zero_sum_partner he]; exact hm.2)⟩
  · intro x hx
    obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, mem_neg_image.mp hxN⟩, by simp⟩
  · rintro ⟨x,y⟩ hu
    have he : x + y = 0 := (Finset.mem_filter.mp hu).2
    change (x,-x) = (x,y)
    rw [zero_sum_partner he]
  · intro x _
    rfl

/-- At zero, equality of the two representation counts already forces symmetry. -/
theorem symmetric_of_zero (A : Finset G) (h : sumRep A 0 = diffRep A 0) : A = negSet A := by
  classical
  rw [sum_zero, diff_zero] at h
  have he : A ∩ negSet A = A := Finset.eq_of_subset_of_card_le
    (fun _ hx => (Finset.mem_inter.mp hx).1) h.ge
  have hsub : A ⊆ negSet A := by
    intro x hx
    have hi : x ∈ A ∩ negSet A := by rw [he]; exact hx
    exact (Finset.mem_inter.mp hi).2
  ext x
  constructor
  · exact fun hx => hsub hx
  · intro hx
    have hxx : -(-x) ∈ A := mem_neg_image.mp (hsub (mem_neg_image.mp hx))
    simpa only [neg_neg] using hxx

/-- Negating the second coordinate bijects the sum and difference fibers. -/
theorem reps_eq_of_symmetric (A : Finset G) (h : A = negSet A) (g : G) :
    sumRep A g = diffRep A g := by
  classical
  have hneg (x : G) (hx : x ∈ A) : -x ∈ A := by
    apply mem_neg_image.mp
    rw [← h]
    exact hx
  change (sumFiber A g).card = (diffFiber A g).card
  apply Finset.card_nbij' (fun u : G × G => (u.1,-u.2)) (fun u : G × G => (u.1,-u.2))
  · rintro ⟨x,y⟩ hu
    have hm : x ∈ A ∧ y ∈ A := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have he : x + y = g := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, hneg y hm.2⟩,
      by simpa only [sub_eq_add_neg, neg_neg] using he⟩
  · rintro ⟨x,y⟩ hu
    have hm : x ∈ A ∧ y ∈ A := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have he : x - y = g := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, hneg y hm.2⟩,
      by simpa only [sub_eq_add_neg] using he⟩
  · rintro ⟨x,y⟩ _
    change (x,-(-y)) = (x,y)
    rw [neg_neg]
  · rintro ⟨x,y⟩ _
    change (x,-(-y)) = (x,y)
    rw [neg_neg]

end TripleGap

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def squareTerm (A : Finset G) (g : G) : ℤ :=
  ((sumRep A g : ℤ) - (diffRep A g : ℤ))^2

/-- An exact identity over the integers; a negative local discrepancy is retained before squaring. -/
theorem square_gap (A : Finset G) :
    2*(energy A : ℤ) = 2*(triples A : ℤ) + ∑ g : G, squareTerm A g := by
  classical
  have hs : (∑ g : G, (sumRep A g : ℤ)^2) = (energy A : ℤ) := by
    exact_mod_cast (rfl : (∑ g : G, (sumRep A g)^2) = energy A)
  have hd : (∑ g : G, (diffRep A g : ℤ)^2) = (energy A : ℤ) := by
    exact_mod_cast sum_diff_sq A
  have ht : (∑ g : G, (sumRep A g : ℤ)*(diffRep A g : ℤ)) = (triples A : ℤ) := by
    exact_mod_cast (triples_count A).symm
  have hsum : (∑ g : G, squareTerm A g) = (energy A : ℤ) + (energy A : ℤ) - 2*(triples A : ℤ) := by
    calc
      _ = ∑ g : G, ((sumRep A g : ℤ)^2 + (diffRep A g : ℤ)^2 -
          2*((sumRep A g : ℤ)*(diffRep A g : ℤ))) := by
        apply Finset.sum_congr rfl
        intro g _
        unfold squareTerm
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hd, ht]
  rw [hsum]
  ring

theorem triples_le_energy (A : Finset G) : triples A ≤ energy A := by
  have h := square_gap A
  have hn : 0 ≤ ∑ g : G, squareTerm A g :=
    Finset.sum_nonneg fun g _ => sq_nonneg _
  omega

/-- The contribution at zero records precisely the asymmetry in the set. -/
theorem symmetry_defect_bound (A : Finset G) :
    ((A.card : ℤ) - ((A ∩ negSet A).card : ℤ))^2 ≤
      2*((energy A : ℤ) - (triples A : ℤ)) := by
  have h := square_gap A
  have hsingle : squareTerm A 0 ≤ ∑ g : G, squareTerm A g :=
    Finset.single_le_sum (f := squareTerm A) (fun g _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [squareTerm, sum_zero, diff_zero] at hsingle
  have hsign : ((A.card : ℤ) - ((A ∩ negSet A).card : ℤ))^2 =
      (((A ∩ negSet A).card : ℤ) - (A.card : ℤ))^2 := by ring
  rw [hsign]
  omega

theorem triples_eq_energy_iff (A : Finset G) :
    triples A = energy A ↔ A = negSet A := by
  constructor
  · intro he
    have hz := symmetry_defect_bound A
    rw [he, sub_self, mul_zero] at hz
    have hn := sq_nonneg ((A.card : ℤ) - ((A ∩ negSet A).card : ℤ))
    have hsq : ((A.card : ℤ) - ((A ∩ negSet A).card : ℤ))^2 = 0 := by omega
    have heq : (A.card : ℤ) = ((A ∩ negSet A).card : ℤ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    apply symmetric_of_zero
    rw [sum_zero, diff_zero]
    exact_mod_cast heq.symm
  · intro h
    rw [triples_count, energy]
    apply Finset.sum_congr rfl
    intro g _
    rw [← reps_eq_of_symmetric A h g, pow_two]

end TripleGap

namespace TripleGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A natural-number version with the count of elements missing their opposite in A. -/
theorem missing_negatives_bound (A : Finset G) :
    (A.card - (A ∩ negSet A).card)^2 ≤ 2*(energy A - triples A) := by
  have hc : (A ∩ negSet A).card ≤ A.card :=
    Finset.card_le_card Finset.inter_subset_left
  have ht := triples_le_energy A
  have h := symmetry_defect_bound A
  zify [hc,ht]
  exact h

end TripleGap
