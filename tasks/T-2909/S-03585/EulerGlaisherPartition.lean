import Mathlib

/-!
# Euler's Partition Theorem (1748) via Glaisher's Explicit Bijection (1883)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `splitTwo_spec` & `splitTwo_unique`: Unique 2-adic decomposition `x = 2^v * k` (`Odd k`) for
   every positive integer `x ≥ 1`.
2. `sum_pow_two_bitsOf` & `bitsOf_sum_pow_two`: Exact binary-set bijection between natural numbers
   `m` and finite sets of bit positions `J : Finset ℕ`.
3. `glaisherEquiv`: **Glaisher's Explicit Bijection (1883)** `OddPart n ≃ DistPart n` mapping each
   odd-part partition of `n` (via binary expansion of multiplicities) to a distinct-part partition
   of `n`, with explicit two-sided inverse.
4. `euler_partition_theorem`: **Euler's Partition Theorem (1748)** — for every `n : ℕ`, the number
   of partitions of `n` into odd parts equals the number of partitions of `n` into distinct parts:
   `Fintype.card (OddPart n) = Fintype.card (DistPart n)`.
-/

namespace EulerGlaisherPartition

open Finset

/-- Partition of `n` into odd parts, represented by multiplicities `f k` of each odd `k ≤ n`. -/
abbrev OddPart (n : ℕ) : Type :=
  { f : Fin (n + 1) → Fin (n + 1) //
    (∀ k : Fin (n + 1), (f k).val ≠ 0 → Odd k.val) ∧
    (∑ k : Fin (n + 1), k.val * (f k).val) = n }

/-- Partition of `n` into distinct positive parts `S ⊆ {1, ..., n}` summing to `n`. -/
abbrev DistPart (n : ℕ) : Type :=
  { S : Finset (Fin (n + 1)) //
    (∀ x ∈ S, 1 ≤ x.val) ∧
    (∑ x ∈ S, x.val) = n }

/-- Exact 2-adic factorization `x = 2^v * k` with `Odd k` (for `x ≥ 1`). -/
def splitTwo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
      if (x + 1) % 2 = 0 then
        have : (x + 1) / 2 < x + 1 := Nat.div_lt_self (Nat.succ_pos x) (by decide)
        let p := splitTwo ((x + 1) / 2)
        (p.1 + 1, p.2)
      else
        (0, x + 1)

theorem splitTwo_spec : ∀ x : ℕ, 1 ≤ x →
    2 ^ (splitTwo x).1 * (splitTwo x).2 = x ∧ Odd (splitTwo x).2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    cases x with
    | zero => omega
    | succ y =>
      unfold splitTwo
      by_cases heven : (y + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hlt : (y + 1) / 2 < y + 1 := Nat.div_lt_self (Nat.succ_pos y) (by decide)
        have hpos : 1 ≤ (y + 1) / 2 := by omega
        obtain ⟨heq, hodd⟩ := ih ((y + 1) / 2) hlt hpos
        refine ⟨?_, hodd⟩
        rw [pow_succ]
        have hdiv : 2 * ((y + 1) / 2) = y + 1 := by omega
        calc
          2 ^ (splitTwo ((y + 1) / 2)).1 * 2 * (splitTwo ((y + 1) / 2)).2
              = 2 * (2 ^ (splitTwo ((y + 1) / 2)).1 * (splitTwo ((y + 1) / 2)).2) := by ring
          _ = 2 * ((y + 1) / 2) := by rw [heq]
          _ = y + 1 := hdiv
      · simp only [heven, ↓reduceIte, pow_zero, one_mul, true_and]
        exact Nat.odd_iff.mpr (by omega)

theorem splitTwo_unique : ∀ (v k : ℕ), Odd k → splitTwo (2 ^ v * k) = (v, k) := by
  intro v
  induction v with
  | zero =>
    intro k hk
    simp only [pow_zero, one_mul]
    have hk_pos : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
    cases k with
    | zero => omega
    | succ y =>
      unfold splitTwo
      have hmod : (y + 1) % 2 ≠ 0 := by
        have := Nat.odd_iff.mp hk; omega
      simp [hmod]
  | succ v ih =>
    intro k hk
    have hpos : 1 ≤ 2 ^ (v + 1) * k := by
      have h2 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
      exact Nat.mul_pos (by positivity) (by omega)
    have hmul : 2 ^ (v + 1) * k = 2 * (2 ^ v * k) := by rw [pow_succ]; ring
    cases hval : 2 ^ (v + 1) * k with
    | zero => omega
    | succ y =>
      unfold splitTwo
      have heven : (y + 1) % 2 = 0 := by rw [← hval, hmul]; omega
      simp only [heven, ↓reduceIte]
      have hdiv : (y + 1) / 2 = 2 ^ v * k := by rw [← hval, hmul]; omega
      rw [hdiv, ih k hk]

/-- Binary set of active bit positions of `m : ℕ`. -/
def bitsOf (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun j => Nat.testBit m j

private lemma testBit_eq_false_of_ge {m j : ℕ} (h : m < j) : Nat.testBit m j = false := by
  refine Nat.testBit_eq_false_of_lt ?_
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  omega

theorem sum_pow_two_bitsOf : ∀ m : ℕ, ∑ j ∈ bitsOf m, 2 ^ j = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [bitsOf]
    have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
    have hih := ih (m / 2) hlt
    have hshift : bitsOf m = (if m % 2 = 1 then {0} else ∅) ∪ (bitsOf (m / 2)).image Nat.succ := by
      ext j
      simp only [bitsOf, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      cases j with
      | zero =>
        simp only [Nat.testBit_zero, decide_eq_true_eq, Nat.succ_ne_zero, and_false, exists_false,
          or_false]
        by_cases hmod : m % 2 = 1
        · simp [hmod]
        · simp [hmod]
      | succ j =>
        have hnot0 : (j + 1) ∉ (if m % 2 = 1 then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or, Nat.testBit_succ, Nat.succ.injEq, exists_eq_right]
        constructor
        · rintro ⟨_, htb⟩
          refine ⟨?_, htb⟩
          by_contra hge
          have hfalse : Nat.testBit (m / 2) j = false := testBit_eq_false_of_ge (by omega)
          rw [hfalse] at htb; cases htb
        · rintro ⟨hj, htb⟩
          exact ⟨by omega, htb⟩
    have hdisj : Disjoint (if m % 2 = 1 then ({0} : Finset ℕ) else ∅) ((bitsOf (m / 2)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
      split_ifs at hx1 <;> simp at hx1
    rw [hshift, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hpow_sum : ∑ j ∈ bitsOf (m / 2), 2 ^ (j + 1) = 2 * ∑ j ∈ bitsOf (m / 2), 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hpow_sum, hih]
    by_cases hmod : m % 2 = 1
    · simp only [hmod, ↓reduceIte, Finset.sum_singleton, pow_zero]
      omega
    · simp only [hmod, ↓reduceIte, Finset.sum_empty, zero_add]
      omega

private lemma testBit_sum_pow_two : ∀ (j : ℕ) (J : Finset ℕ),
    Nat.testBit (∑ i ∈ J, 2 ^ i) j = decide (j ∈ J) := by
  intro j
  induction j with
  | zero =>
    intro J
    rw [Nat.testBit_zero]
    have hmod_rest : (∑ i ∈ J.erase 0, 2 ^ i) % 2 = 0 := by
      have hdvd : 2 ∣ ∑ i ∈ J.erase 0, 2 ^ i := by
        refine Finset.dvd_sum fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have h1 : i = (i - 1) + 1 := by omega
        rw [h1, pow_succ]
        exact dvd_mul_left 2 _
      exact Nat.mod_eq_zero_of_dvd hdvd
    by_cases h0 : 0 ∈ J
    · rw [← Finset.add_sum_erase J (fun i => 2 ^ i) h0, pow_zero]
      simp only [h0, decide_true, decide_eq_true_eq]
      omega
    · have her : J.erase 0 = J := Finset.erase_eq_of_notMem h0
      rw [her] at hmod_rest
      simp only [h0, decide_false, decide_eq_false_iff_not]
      omega
  | succ j ih =>
    intro J
    rw [Nat.testBit_succ]
    let J' : Finset ℕ := (J.erase 0).image (· - 1)
    have hdiv : (∑ i ∈ J, 2 ^ i) / 2 = ∑ i ∈ J', 2 ^ i := by
      have hrest : ∑ i ∈ J.erase 0, 2 ^ i = 2 * ∑ i ∈ J', 2 ^ i := by
        have hinj : Set.InjOn (· - 1) ((J.erase 0 : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
          omega
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have h1 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      by_cases h0 : 0 ∈ J
      · rw [← Finset.add_sum_erase J (fun i => 2 ^ i) h0, pow_zero, hrest]
        omega
      · rw [Finset.erase_eq_of_notMem h0] at hrest
        rw [hrest]
        omega
    rw [hdiv, ih J']
    have hmem : (j ∈ J') ↔ (j + 1 ∈ J) := by
      simp only [J', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨i, ⟨hi0, hiJ⟩, hij⟩
        have : j + 1 = i := by omega
        rwa [this]
      · intro hjJ
        exact ⟨j + 1, ⟨Nat.succ_ne_zero j, hjJ⟩, by omega⟩
    simp [hmem]

theorem bitsOf_sum_pow_two (J : Finset ℕ) : bitsOf (∑ i ∈ J, 2 ^ i) = J := by
  ext j
  simp only [bitsOf, Finset.mem_filter, Finset.mem_range, testBit_sum_pow_two, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hj
    refine ⟨?_, hj⟩
    have hle : 2 ^ j ≤ ∑ i ∈ J, 2 ^ i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega

/-- Raw natural-number set of distinct parts produced by Glaisher's map. -/
private def glaisherRaw (n : ℕ) (f : OddPart n) : Finset ℕ :=
  Finset.univ.biUnion fun k : Fin (n + 1) =>
    (bitsOf (f.1 k).val).image fun j => 2 ^ j * k.val

private lemma glaisherRaw_lt {n : ℕ} (f : OddPart n) {x : ℕ} (hx : x ∈ glaisherRaw n f) :
    x < n + 1 := by
  rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
  rcases Finset.mem_image.mp hxk with ⟨j, hj, rfl⟩
  have hpow_le : 2 ^ j ≤ (f.1 k).val := by
    rw [← sum_pow_two_bitsOf (f.1 k).val]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  have hterm_le : k.val * (f.1 k).val ≤ n := by
    calc k.val * (f.1 k).val
        ≤ ∑ i : Fin (n + 1), i.val * (f.1 i).val :=
          Finset.single_le_sum (f := fun i : Fin (n + 1) => i.val * (f.1 i).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      _ = n := f.2.2
  have h1 : 2 ^ j * k.val ≤ k.val * (f.1 k).val := by
    rw [mul_comm (2 ^ j)]
    exact Nat.mul_le_mul_left k.val hpow_le
  omega

/-- Glaisher's forward map as a finite set of elements in `Fin (n + 1)`. -/
def glaisherToFinset (n : ℕ) (f : OddPart n) : Finset (Fin (n + 1)) :=
  (glaisherRaw n f).attach.image fun x => ⟨x.1, glaisherRaw_lt f x.2⟩

private lemma mem_glaisherToFinset {n : ℕ} (f : OddPart n) (x : Fin (n + 1)) :
    x ∈ glaisherToFinset n f ↔
      ∃ (k : Fin (n + 1)) (j : ℕ), j ∈ bitsOf (f.1 k).val ∧ x.val = 2 ^ j * k.val := by
  unfold glaisherToFinset glaisherRaw
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_biUnion,
    Finset.mem_univ]
  constructor
  · rintro ⟨a, ⟨k, j, hj, rfl⟩, hax⟩
    exact ⟨k, j, hj, (congrArg Fin.val hax).symm⟩
  · rintro ⟨k, j, hj, hval⟩
    exact ⟨x.val, ⟨k, j, hj, hval.symm⟩, Fin.ext rfl⟩

/-- **Glaisher's Explicit Bijection (1883)** between odd-part partitions and distinct-part partitions of `n`. -/
def glaisherEquiv (n : ℕ) : OddPart n ≃ DistPart n where
  toFun f :=
    ⟨glaisherToFinset n f, by
      have hpos_raw : ∀ x ∈ glaisherRaw n f, 1 ≤ x := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
        rcases Finset.mem_image.mp hxk with ⟨j, hj, rfl⟩
        have hfk_ne : (f.1 k).val ≠ 0 := by
          intro h0; rw [h0] at hj; simp [bitsOf] at hj
        have hk1 : 1 ≤ k.val := by rcases f.2.1 k hfk_ne with ⟨m, hm⟩; omega
        exact Nat.mul_pos (by positivity) (by omega)
      have hsum_raw : ∑ x ∈ glaisherRaw n f, x = n := by
        unfold glaisherRaw
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
            (fun k => (bitsOf (f.1 k).val).image fun j => 2 ^ j * k.val) := by
          intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨j₁, hj1, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j₂, hj2, heq⟩
          have h1_ne : (f.1 k₁).val ≠ 0 := by intro h0; rw [h0] at hj1; simp [bitsOf] at hj1
          have h2_ne : (f.1 k₂).val ≠ 0 := by intro h0; rw [h0] at hj2; simp [bitsOf] at hj2
          have hs1 := splitTwo_unique j₁ k₁.val (f.2.1 k₁ h1_ne)
          have hs2 := splitTwo_unique j₂ k₂.val (f.2.1 k₂ h2_ne)
          rw [heq] at hs2
          have hpair : (j₁, k₁.val) = (j₂, k₂.val) := hs1.symm.trans hs2
          exact hne (Fin.ext (Prod.mk.inj hpair).2)
        rw [Finset.sum_biUnion hdisj]
        have hterm : ∀ k : Fin (n + 1),
            ∑ x ∈ (bitsOf (f.1 k).val).image (fun j => 2 ^ j * k.val), x = k.val * (f.1 k).val := by
          intro k
          by_cases hfk : (f.1 k).val = 0
          · simp [hfk, bitsOf]
          · have hinj : Set.InjOn (fun j => 2 ^ j * k.val) ((bitsOf (f.1 k).val : Finset ℕ) : Set ℕ) := by
              intro j₁ _ j₂ _ heq
              dsimp only at heq
              have hs1 := splitTwo_unique j₁ k.val (f.2.1 k hfk)
              have hs2 := splitTwo_unique j₂ k.val (f.2.1 k hfk)
              rw [heq] at hs1
              exact (Prod.mk.inj (hs1.symm.trans hs2)).1
            rw [Finset.sum_image hinj, ← Finset.sum_mul, sum_pow_two_bitsOf, mul_comm]
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        exact f.2.2
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact hpos_raw y.1 y.2
      · unfold glaisherToFinset
        rw [Finset.sum_image]
        · exact (Finset.sum_attach (glaisherRaw n f) (fun x => x)).trans hsum_raw
        · intro a _ b _ hab
          exact Subtype.ext (congrArg Fin.val hab)⟩
  invFun S :=
    let bucket : Fin (n + 1) → Finset (Fin (n + 1)) := fun k =>
      S.1.filter fun x => (splitTwo x.val).2 = k.val
    let multVal : Fin (n + 1) → ℕ := fun k =>
      ∑ x ∈ bucket k, 2 ^ (splitTwo x.val).1
    have hsum_all : ∑ k : Fin (n + 1), k.val * multVal k = n := by
      have hterm : ∀ k : Fin (n + 1), k.val * multVal k = ∑ x ∈ bucket k, x.val := by
        intro k
        dsimp only [multVal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmemS : x ∈ S.1 := (Finset.mem_filter.mp hx).1
        have hodd_eq : (splitTwo x.val).2 = k.val := (Finset.mem_filter.mp hx).2
        rw [mul_comm, ← hodd_eq]
        exact (splitTwo_spec x.val (S.2.1 x hmemS)).1
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      have hpart : S.1 = Finset.univ.biUnion bucket := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, bucket]
        constructor
        · intro hx
          have hspec := splitTwo_spec x.val (S.2.1 x hx)
          have hle_x : (splitTwo x.val).2 ≤ x.val := by
            have h1 : 1 ≤ 2 ^ (splitTwo x.val).1 := Nat.one_le_two_pow
            calc (splitTwo x.val).2 = 1 * (splitTwo x.val).2 := (one_mul _).symm
              _ ≤ 2 ^ (splitTwo x.val).1 * (splitTwo x.val).2 := Nat.mul_le_mul_right _ h1
              _ = x.val := hspec.1
          exact ⟨⟨(splitTwo x.val).2, by omega⟩, hx, rfl⟩
        · rintro ⟨_, hx, _⟩; exact hx
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) bucket := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (Fin.ext (e1.symm.trans e2))
      rw [← Finset.sum_biUnion hdisj, ← hpart]
      exact S.2.2
    have hodd_mult : ∀ k : Fin (n + 1), multVal k ≠ 0 → Odd k.val := by
      intro k hne
      have hb_ne : (bucket k).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        simp [multVal, hempty]
      obtain ⟨x, hx⟩ := hb_ne
      have hmemS : x ∈ S.1 := (Finset.mem_filter.mp hx).1
      have heq : (splitTwo x.val).2 = k.val := (Finset.mem_filter.mp hx).2
      rw [← heq]
      exact (splitTwo_spec x.val (S.2.1 x hmemS)).2
    have hle_n : ∀ k : Fin (n + 1), multVal k < n + 1 := by
      intro k
      by_cases h0 : multVal k = 0
      · omega
      · have hk1 : 1 ≤ k.val := by rcases hodd_mult k h0 with ⟨m, hm⟩; omega
        have hle : k.val * multVal k ≤ n := by
          calc k.val * multVal k
              ≤ ∑ i : Fin (n + 1), i.val * multVal i :=
                Finset.single_le_sum (f := fun i : Fin (n + 1) => i.val * multVal i)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            _ = n := hsum_all
        have h1 : multVal k ≤ k.val * multVal k := by
          calc multVal k = 1 * multVal k := (one_mul _).symm
            _ ≤ k.val * multVal k := Nat.mul_le_mul_right _ hk1
        omega
    ⟨fun k => ⟨multVal k, hle_n k⟩, hodd_mult, hsum_all⟩
  left_inv f := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    dsimp only
    let bk : Finset (Fin (n + 1)) :=
      (glaisherToFinset n f).filter fun x => (splitTwo x.val).2 = k.val
    change ∑ x ∈ bk, 2 ^ (splitTwo x.val).1 = (f.1 k).val
    by_cases hfk : (f.1 k).val = 0
    · rw [hfk]
      refine Finset.sum_eq_zero fun x hx => ?_
      exfalso
      rcases Finset.mem_filter.mp hx with ⟨hx_in, hodd_eq⟩
      rcases (mem_glaisherToFinset f x).mp hx_in with ⟨k', j, hj, hx_val⟩
      have hfk'_ne : (f.1 k').val ≠ 0 := by intro h0; rw [h0] at hj; simp [bitsOf] at hj
      have hs := splitTwo_unique j k'.val (f.2.1 k' hfk'_ne)
      rw [← hx_val] at hs
      have hk_eq : k' = k := Fin.ext (by rw [← hodd_eq, hs])
      subst hk_eq
      exact hfk'_ne hfk
    · have himg_exps : bk.image (fun x => (splitTwo x.val).1) = bitsOf (f.1 k).val := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, bk]
        constructor
        · rintro ⟨x, ⟨hx_in, hodd_eq⟩, rfl⟩
          rcases (mem_glaisherToFinset f x).mp hx_in with ⟨k', j', hj', hx_val⟩
          have hfk'_ne : (f.1 k').val ≠ 0 := by intro h0; rw [h0] at hj'; simp [bitsOf] at hj'
          have hs := splitTwo_unique j' k'.val (f.2.1 k' hfk'_ne)
          rw [← hx_val] at hs
          have hk_eq : k' = k := Fin.ext (by rw [← hodd_eq, hs])
          subst hk_eq
          have hj_eq : (splitTwo x.val).1 = j' := by rw [hs]
          rwa [hj_eq]
        · intro hj
          have hmem_raw : 2 ^ j * k.val ∈ glaisherRaw n f :=
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
          have hlt : 2 ^ j * k.val < n + 1 := glaisherRaw_lt f hmem_raw
          have hs := splitTwo_unique j k.val (f.2.1 k hfk)
          refine ⟨⟨2 ^ j * k.val, hlt⟩, ⟨?_, by simp [hs]⟩, by simp [hs]⟩
          exact (mem_glaisherToFinset f ⟨2 ^ j * k.val, hlt⟩).mpr ⟨k, j, hj, rfl⟩
      have hinj_exps : Set.InjOn (fun x : Fin (n + 1) => (splitTwo x.val).1) (bk : Set (Fin (n + 1))) := by
        intro x hx y hy hveq
        dsimp only at hveq
        have hx_odd : (splitTwo x.val).2 = k.val := (Finset.mem_filter.mp hx).2
        have hy_odd : (splitTwo y.val).2 = k.val := (Finset.mem_filter.mp hy).2
        have hx1 : 1 ≤ x.val := by
          rcases (mem_glaisherToFinset f x).mp (Finset.mem_filter.mp hx).1 with ⟨k', j, hj, hxv⟩
          have hfk'_ne : (f.1 k').val ≠ 0 := by intro h0; rw [h0] at hj; simp [bitsOf] at hj
          have hk'1 : 1 ≤ k'.val := by rcases f.2.1 k' hfk'_ne with ⟨m, hm⟩; omega
          rw [hxv]; exact Nat.mul_pos (by positivity) (by omega)
        have hy1 : 1 ≤ y.val := by
          rcases (mem_glaisherToFinset f y).mp (Finset.mem_filter.mp hy).1 with ⟨k', j, hj, hyv⟩
          have hfk'_ne : (f.1 k').val ≠ 0 := by intro h0; rw [h0] at hj; simp [bitsOf] at hj
          have hk'1 : 1 ≤ k'.val := by rcases f.2.1 k' hfk'_ne with ⟨m, hm⟩; omega
          rw [hyv]; exact Nat.mul_pos (by positivity) (by omega)
        apply Fin.ext
        rw [← (splitTwo_spec x.val hx1).1, ← (splitTwo_spec y.val hy1).1, hveq, hx_odd, hy_odd]
      have hsum_eq : ∑ x ∈ bk, 2 ^ (splitTwo x.val).1 = ∑ j ∈ bk.image (fun x => (splitTwo x.val).1), 2 ^ j :=
        (Finset.sum_image hinj_exps).symm
      rw [hsum_eq, himg_exps, sum_pow_two_bitsOf]
  right_inv S := by
    apply Subtype.ext
    ext x
    dsimp only
    rw [mem_glaisherToFinset]
    constructor
    · rintro ⟨k, j, hj, hval⟩
      let bk := S.1.filter fun y => (splitTwo y.val).2 = k.val
      have hinj_bk : Set.InjOn (fun y : Fin (n + 1) => (splitTwo y.val).1) (bk : Set (Fin (n + 1))) := by
        intro u hu v hv hveq
        dsimp only at hveq
        have huS : u ∈ S.1 := (Finset.mem_filter.mp hu).1
        have hvS : v ∈ S.1 := (Finset.mem_filter.mp hv).1
        have hu_o : (splitTwo u.val).2 = k.val := (Finset.mem_filter.mp hu).2
        have hv_o : (splitTwo v.val).2 = k.val := (Finset.mem_filter.mp hv).2
        apply Fin.ext
        rw [← (splitTwo_spec u.val (S.2.1 u huS)).1, ← (splitTwo_spec v.val (S.2.1 v hvS)).1, hveq, hu_o, hv_o]
      have hmult_eq : ∑ y ∈ bk, 2 ^ (splitTwo y.val).1 = ∑ i ∈ bk.image (fun y => (splitTwo y.val).1), 2 ^ i :=
        (Finset.sum_image hinj_bk).symm
      have hj_in_exps : j ∈ bk.image (fun y => (splitTwo y.val).1) := by
        rw [← bitsOf_sum_pow_two (bk.image fun y => (splitTwo y.val).1), ← hmult_eq]
        exact hj
      rcases Finset.mem_image.mp hj_in_exps with ⟨y, hy_bk, hy_v⟩
      have hyS : y ∈ S.1 := (Finset.mem_filter.mp hy_bk).1
      have hy_o : (splitTwo y.val).2 = k.val := (Finset.mem_filter.mp hy_bk).2
      have hyx : y = x := by
        apply Fin.ext
        rw [hval, ← hy_v, ← hy_o]
        exact (splitTwo_spec y.val (S.2.1 y hyS)).1.symm
      rwa [← hyx]
    · intro hxS
      have hx1 := S.2.1 x hxS
      obtain ⟨hspec, _⟩ := splitTwo_spec x.val hx1
      set v := (splitTwo x.val).1
      set k_val := (splitTwo x.val).2
      have hk_le : k_val < n + 1 := by
        have h1 : k_val ≤ x.val := by
          have h2 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
          calc k_val = 1 * k_val := (one_mul _).symm
            _ ≤ 2 ^ v * k_val := Nat.mul_le_mul_right _ h2
            _ = x.val := hspec
        omega
      let k : Fin (n + 1) := ⟨k_val, hk_le⟩
      let bk := S.1.filter fun y => (splitTwo y.val).2 = k.val
      have hx_bk : x ∈ bk := Finset.mem_filter.mpr ⟨hxS, rfl⟩
      have hinj_bk : Set.InjOn (fun y : Fin (n + 1) => (splitTwo y.val).1) (bk : Set (Fin (n + 1))) := by
        intro u hu v' hv' hveq
        dsimp only at hveq
        have huS : u ∈ S.1 := (Finset.mem_filter.mp hu).1
        have hvS : v' ∈ S.1 := (Finset.mem_filter.mp hv').1
        have hu_o : (splitTwo u.val).2 = k.val := (Finset.mem_filter.mp hu).2
        have hv_o : (splitTwo v'.val).2 = k.val := (Finset.mem_filter.mp hv').2
        apply Fin.ext
        rw [← (splitTwo_spec u.val (S.2.1 u huS)).1, ← (splitTwo_spec v'.val (S.2.1 v' hvS)).1, hveq, hu_o, hv_o]
      have hmult_eq : ∑ y ∈ bk, 2 ^ (splitTwo y.val).1 = ∑ i ∈ bk.image (fun y => (splitTwo y.val).1), 2 ^ i :=
        (Finset.sum_image hinj_bk).symm
      have hv_bits : v ∈ bitsOf (∑ y ∈ bk, 2 ^ (splitTwo y.val).1) := by
        rw [hmult_eq, bitsOf_sum_pow_two]
        exact Finset.mem_image.mpr ⟨x, hx_bk, rfl⟩
      exact ⟨k, v, hv_bits, hspec.symm⟩

/-- **Euler's Partition Theorem (1748)** (proved 100% from scratch via Glaisher's bijection):
    For every `n : ℕ`, the number of partitions of `n` into odd parts equals the number of
    partitions of `n` into distinct parts. -/
theorem euler_partition_theorem (n : ℕ) :
    Fintype.card (OddPart n) = Fintype.card (DistPart n) :=
  Fintype.card_congr (glaisherEquiv n)

end EulerGlaisherPartition
