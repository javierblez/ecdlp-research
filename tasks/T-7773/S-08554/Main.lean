import Mathlib

open scoped Classical

namespace ECDLP.R984

/-- Number of affine `y`-coordinates on the quadratic twist fiber
`d * y^2 = r` over `ZMod p` (with `p` an odd prime). -/
noncomputable def sqFiberCard (p : ℕ) [Fact (Nat.Prime p)] (d r : ZMod p) : ℕ :=
  (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)).card

/-- Number of points (including the point at infinity) on the quadratic twist
`d * y^2 = x^3 + a*x + b` over `ZMod p`. -/
noncomputable def twistedCurveCard (p : ℕ) [Fact (Nat.Prime p)]
    (d a b : ZMod p) : ℕ :=
  1 + ∑ x : ZMod p, sqFiberCard p d (x ^ 3 + a * x + b)

lemma two_ne_zero_zmod (p : ℕ) [Fact (Nat.Prime p)] (hpodd : p % 2 = 1) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hp : Nat.Prime p := Fact.out
  have hpge : 2 ≤ p := hp.two_le
  have hple : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

lemma fiber_zero_card (p : ℕ) [Fact (Nat.Prime p)] (d : ZMod p) (hd0 : d ≠ 0) :
    (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = 0)).card = 1 := by
  have hset : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = 0)) =
      ({0} : Finset (ZMod p)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      rcases mul_eq_zero.mp hy with hd | hy2
      · exact absurd hd hd0
      · exact sq_eq_zero_iff.mp hy2
    · intro hy
      rw [hy]
      simp
  rw [hset, Finset.card_singleton]

lemma sq_fiber_card_of_root (p : ℕ) [Fact (Nat.Prime p)] (hpodd : p % 2 = 1)
    (r x : ZMod p) (hx : x ^ 2 = r) (hr0 : r ≠ 0) :
    (Finset.univ.filter (fun y : ZMod p => y ^ 2 = r)).card = 2 := by
  have hx0 : x ≠ 0 := by
    intro h
    apply hr0
    rw [← hx, h]
    simp
  have hxneg : x ≠ -x := by
    intro h
    have h2x : (2 : ZMod p) * x = 0 := by
      calc (2 : ZMod p) * x = x + x := by ring
        _ = x + (-x) := congrArg (fun z => x + z) h
        _ = 0 := add_neg_cancel x
    have h2 : (2 : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h2x with h2 | hx0'
      · exact h2
      · exact absurd hx0' hx0
    exact two_ne_zero_zmod p hpodd h2
  have hset : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = r)) =
      ({x, -x} : Finset (ZMod p)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      have hprod : (y - x) * (y + x) = 0 := by
        have hring : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
        rw [hring, hy, hx, sub_self]
      rcases mul_eq_zero.mp hprod with h1 | h1
      · left
        exact sub_eq_zero.mp h1
      · right
        exact eq_neg_of_add_eq_zero_left h1
    · intro hy
      rcases hy with hy | hy
      · rw [hy]; exact hx
      · rw [hy]; simp [hx]
  rw [hset, Finset.card_pair hxneg]

lemma scaled_fiber_card_of_root (p : ℕ) [Fact (Nat.Prime p)] (hpodd : p % 2 = 1)
    (d r x : ZMod p) (hd0 : d ≠ 0) (hx : d * x ^ 2 = r) (hr0 : r ≠ 0) :
    (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)).card = 2 := by
  have hx0 : x ≠ 0 := by
    intro h
    apply hr0
    rw [← hx, h]
    simp
  have hxneg : x ≠ -x := by
    intro h
    have h2x : (2 : ZMod p) * x = 0 := by
      calc (2 : ZMod p) * x = x + x := by ring
        _ = x + (-x) := congrArg (fun z => x + z) h
        _ = 0 := add_neg_cancel x
    have h2 : (2 : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h2x with h2 | hx0'
      · exact h2
      · exact absurd hx0' hx0
    exact two_ne_zero_zmod p hpodd h2
  have hset : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)) =
      ({x, -x} : Finset (ZMod p)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      have hsub : d * (y ^ 2 - x ^ 2) = 0 := by
        have hring : d * (y ^ 2 - x ^ 2) = d * y ^ 2 - d * x ^ 2 := by ring
        rw [hring, hy, hx, sub_self]
      have hsq : y ^ 2 - x ^ 2 = 0 := by
        rcases mul_eq_zero.mp hsub with hd | hsq
        · exact absurd hd hd0
        · exact hsq
      have hprod : (y - x) * (y + x) = 0 := by
        have hring : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
        rw [hring, hsq]
      rcases mul_eq_zero.mp hprod with h1 | h1
      · left
        exact sub_eq_zero.mp h1
      · right
        exact eq_neg_of_add_eq_zero_left h1
    · intro hy
      rcases hy with hy | hy
      · rw [hy]; exact hx
      · rw [hy]; simp [hx]
  rw [hset, Finset.card_pair hxneg]

lemma exists_scaled_root_of_nonsquare (p : ℕ) [Fact (Nat.Prime p)] (hpodd : p % 2 = 1)
    (d r : ZMod p) (hd : ∀ u : ZMod p, u ^ 2 ≠ d)
    (hrns : ∀ u : ZMod p, u ^ 2 ≠ r) (hr0 : r ≠ 0) :
    ∃ y : ZMod p, d * y ^ 2 = r := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    exact hd 0 (by simp [h])
  let N : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x ≠ 0)
  have hNcard : N.card = p - 1 := by
    have hN : N = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp [N]
    rw [hN, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p))]
    simp [ZMod.card]
  let Q : Finset (ZMod p) :=
    Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = r)
  have hQcard : 2 * Q.card = p - 1 := by
    have hmap : ∀ x ∈ N, x ^ 2 ∈ Q := by
      intro x hx
      have hx0 : x ≠ 0 := by simpa [N] using hx
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨pow_ne_zero 2 hx0, ⟨x, rfl⟩⟩
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun x : ZMod p => x ^ 2) (s := N) (t := Q) hmap
    have hfun : ∀ r ∈ Q, (N.filter (fun x : ZMod p => x ^ 2 = r)).card = 2 := by
      intro r hr
      have hrQ : r ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = r := by simpa [Q] using hr
      have hfiltereq : N.filter (fun x : ZMod p => x ^ 2 = r) =
          Finset.univ.filter (fun x : ZMod p => x ^ 2 = r) := by
        ext x
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          exact h.2
        · intro hx2
          refine ⟨?_, hx2⟩
          intro hx0
          apply hrQ.1
          rw [← hx2, hx0]
          simp
      rw [hfiltereq]
      rcases hrQ.2 with ⟨x, hx⟩
      exact sq_fiber_card_of_root p hpodd r x hx hrQ.1
    have hsum' : N.card = 2 * Q.card := by
      rw [hsum]
      calc Q.sum (fun r : ZMod p => (N.filter (fun x : ZMod p => x ^ 2 = r)).card)
          = Q.sum (fun _ : ZMod p => (2 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hfun r hr
        _ = 2 * Q.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hsum', hNcard]
  let D : Finset (ZMod p) := Q.image (fun q : ZMod p => d * q)
  have hDcard : D.card = Q.card := by
    rw [show D = Q.image (fun q : ZMod p => d * q) from rfl]
    exact Finset.card_image_of_injective Q (fun x y hxy => mul_left_cancel₀ hd0 hxy)
  have hdisj : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro q hqQ hqD
    simp only [D, Finset.mem_image] at hqD
    rcases hqD with ⟨q0, hq0Q, hq0eq⟩
    -- hq0eq : d * q0 = q
    have hqprops : q ≠ 0 ∧ ∃ y : ZMod p, y ^ 2 = q := by simpa [Q] using hqQ
    have hq0props : q0 ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = q0 := by simpa [Q] using hq0Q
    rcases hqprops.2 with ⟨y, hy⟩
    rcases hq0props.2 with ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h
      apply hq0props.1
      rw [← hx, h]
      simp
    have hy2 : y ^ 2 = d * x ^ 2 := by
      rw [hy, ← hq0eq, hx]
    have hdsq : d = (y * x⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, hy2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx0), mul_one]
    exact hd (y * x⁻¹) hdsq.symm
  have hQsubN : Q ⊆ N := by
    intro q hq
    have hqprops : q ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = q := by simpa [Q] using hq
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hqprops.1
  have hDsubN : D ⊆ N := by
    intro q hqD
    simp only [D, Finset.mem_image] at hqD
    rcases hqD with ⟨q0, hq0Q, hq0eq⟩
    have hq0props : q0 ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = q0 := by simpa [Q] using hq0Q
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hq0eq]
    exact mul_ne_zero hd0 hq0props.1
  have hunionsub : Q ∪ D ⊆ N := Finset.union_subset hQsubN hDsubN
  have hunioncard : (Q ∪ D).card = p - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hDcard]
    have h2 : Q.card + Q.card = 2 * Q.card := by ring
    rw [h2, hQcard]
  have hunionN : Q ∪ D = N := by
    apply Finset.eq_of_subset_of_card_le hunionsub
    rw [hunioncard, hNcard]
  have hrN : r ∈ N := by
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr0
  have hrUnion : r ∈ Q ∪ D := by
    rw [hunionN]
    exact hrN
  rcases Finset.mem_union.mp hrUnion with hrQ | hrD
  · have hrprops : r ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = r := by simpa [Q] using hrQ
    rcases hrprops.2 with ⟨x, hx⟩
    exact absurd hx (hrns x)
  · simp only [D, Finset.mem_image] at hrD
    rcases hrD with ⟨q, hqQ, hqr⟩
    have hqprops : q ≠ 0 ∧ ∃ x : ZMod p, x ^ 2 = q := by simpa [Q] using hqQ
    rcases hqprops.2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [hx, hqr]

lemma sqFiberCard_complementarity (p : ℕ) [Fact (Nat.Prime p)]
    (hpodd : p % 2 = 1) (d : ZMod p) (hd : ∀ u : ZMod p, u ^ 2 ≠ d)
    (r : ZMod p) :
    sqFiberCard p 1 r + sqFiberCard p d r = 2 := by
  unfold sqFiberCard
  have hd0 : d ≠ 0 := by
    intro h
    exact hd 0 (by simp [h])
  have h1eq : (Finset.univ.filter (fun y : ZMod p => (1 : ZMod p) * y ^ 2 = r)) =
      Finset.univ.filter (fun y : ZMod p => y ^ 2 = r) := by
    ext y
    simp
  by_cases hr0 : r = 0
  · subst r
    rw [h1eq]
    have h1 : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0)).card = 1 := by
      simpa using fiber_zero_card p (1 : ZMod p) one_ne_zero
    have hd1 : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = 0)).card = 1 :=
      fiber_zero_card p d hd0
    rw [h1, hd1]
  · by_cases hsq : ∃ x : ZMod p, x ^ 2 = r
    · rcases hsq with ⟨x, hx⟩
      have h1 : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = r)).card = 2 :=
        sq_fiber_card_of_root p hpodd r x hx hr0
      have hdEmpty : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        have hy0 : y ≠ 0 := by
          intro h
          apply hr0
          rw [← hy, h]
          simp
        have hxy : x ^ 2 = d * y ^ 2 := by
          rw [hx, ← hy]
        have hdsq : d = (x * y⁻¹) ^ 2 := by
          rw [mul_pow, inv_pow, hxy, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 hy0), mul_one]
        exact hd (x * y⁻¹) hdsq.symm
      have hd : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)).card = 0 := by
        rw [hdEmpty, Finset.card_empty]
      rw [h1eq, h1, hd]
    · have hrns : ∀ u : ZMod p, u ^ 2 ≠ r := by
        intro u hu
        exact hsq ⟨u, hu⟩
      rcases exists_scaled_root_of_nonsquare p hpodd d r hd hrns hr0 with ⟨y, hy⟩
      have hd1 : (Finset.univ.filter (fun y : ZMod p => d * y ^ 2 = r)).card = 2 :=
        scaled_fiber_card_of_root p hpodd d r y hd0 hy hr0
      have h1Empty : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = r)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, hy⟩
      have h1 : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = r)).card = 0 := by
        rw [h1Empty, Finset.card_empty]
      rw [h1eq, h1, hd1]

theorem twistedCurveCard_sum (p : ℕ) [Fact (Nat.Prime p)]
    (hpodd : p % 2 = 1) (d a b : ZMod p) (hd : ∀ u : ZMod p, u ^ 2 ≠ d) :
    twistedCurveCard p 1 a b + twistedCurveCard p d a b = 2 * p + 2 := by
  unfold twistedCurveCard
  have hfiber : ∀ x : ZMod p,
      sqFiberCard p 1 (x ^ 3 + a * x + b) + sqFiberCard p d (x ^ 3 + a * x + b) = 2 := by
    intro x
    exact sqFiberCard_complementarity p hpodd d hd (x ^ 3 + a * x + b)
  calc
    (1 + ∑ x : ZMod p, sqFiberCard p 1 (x ^ 3 + a * x + b)) +
        (1 + ∑ x : ZMod p, sqFiberCard p d (x ^ 3 + a * x + b))
        = 2 + ∑ x : ZMod p,
            (sqFiberCard p 1 (x ^ 3 + a * x + b) +
              sqFiberCard p d (x ^ 3 + a * x + b)) := by
          rw [Finset.sum_add_distrib]
          ring
    _ = 2 + ∑ x : ZMod p, (2 : ℕ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          exact hfiber x
    _ = 2 * p + 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card]
          ring

/-- Packaged `ECDLP.R984.H1`: exact quadratic-twist fiber complementarity and
exact curve/twist order sum (trace negation). -/
theorem H1 (p : ℕ) [Fact (Nat.Prime p)] (hpodd : p % 2 = 1)
    (d a b : ZMod p) (hd : ∀ u : ZMod p, u ^ 2 ≠ d)
    (r : ZMod p) :
    (sqFiberCard p 1 r + sqFiberCard p d r = 2) ∧
    (twistedCurveCard p 1 a b + twistedCurveCard p d a b = 2 * p + 2) := by
  constructor
  · exact sqFiberCard_complementarity p hpodd d hd r
  · exact twistedCurveCard_sum p hpodd d a b hd

end ECDLP.R984
