import Mathlib

/-!
# Singleton Bound (1964), Hamming Sphere-Packing Bound (1950), &
# Kraft's Inequality for Binary Prefix-Free Codes (1949) in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational theorems of algebraic coding
theory and information theory:

1. **Singleton Bound (Singleton, IEEE TIT 1964)**:
   - **Exact `q`-ary Singleton Bound (`singleton_bound`)**:
     for ANY finite alphabet `α` (`Fintype α`), block length `n`, minimum distance `1 ≤ d ≤ n`,
     and ANY code `C : Finset (Fin n → α)` where distinct codewords differ in at least `d`
     coordinates, projecting onto the first `n - d + 1` coordinates is injective on `C`, yielding
     **`C.card ≤ (Fintype.card α) ^ (n - d + 1)`**!

2. **Hamming Sphere-Packing Bound (Hamming, BSTJ 1950)**:
   - **Hamming Distance Triangle Inequality (`hamDist_triangle`)**:
     `hamDist x y ≤ hamDist x z + hamDist z y` for all `x, y, z : Fin n → α`.
   - **Disjoint Decoding Balls & Sphere-Packing Bound (`hamming_sphere_packing_bound`)**:
     for ANY `t`-error-correcting code `C` (minimum distance `≥ 2 * t + 1`), the Hamming balls
     `hamBall x t` (`x ∈ C`) are pairwise disjoint inside `Fin n → α`, yielding
     **`∑ c ∈ C, (hamBall c t).card ≤ (Fintype.card α) ^ n`** (and `C.card * V ≤ (Fintype.card α) ^ n`)!

3. **Kraft's Inequality for Binary Prefix-Free Codes (Kraft 1949 / McMillan 1956)**:
   - **Integer & Rational Kraft's Inequality (`kraft_inequality`)**:
     for ANY finite prefix-free binary code `C : Finset (List Bool)` with maximum length `L`
     (`∀ w ∈ C, w.length ≤ L`):
     1. **`∑ w ∈ C, 2 ^ (L - w.length) ≤ 2 ^ L`**, AND
     2. **`∑ w ∈ C, ((1 : ℚ) / 2) ^ w.length ≤ 1`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CodingBoundsKraft

/-! ### Section 1: Singleton Bound (1964) & Hamming Sphere-Packing Bound (1950) -/

/-- Hamming distance between two length-`n` words over `α`. -/
def hamDist {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Hamming ball of radius `t` around `x : Fin n → α`. -/
def hamBall {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (x : Fin n → α) (t : ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter (fun z => hamDist x z ≤ t)

/-- **Hamming Distance Symmetry**: `hamDist x y = hamDist y x`. -/
theorem hamDist_symm {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    hamDist x y = hamDist y x := by
  unfold hamDist
  congr 1
  ext i
  simp [ne_comm]

/-- **Hamming Distance Triangle Inequality**: `hamDist x y ≤ hamDist x z + hamDist z y`. -/
theorem hamDist_triangle {α : Type*} [DecidableEq α] {n : ℕ} (x y z : Fin n → α) :
    hamDist x y ≤ hamDist x z + hamDist z y := by
  unfold hamDist
  have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ y i) ⊆
      Finset.univ.filter (fun i : Fin n => x i ≠ z i) ∪
      Finset.univ.filter (fun i : Fin n => z i ≠ y i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxz : x i = z i
    · right; rwa [← hxz]
    · left; exact hxz
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **Singleton Bound (IEEE TIT 1964)**:
    any code `C : Finset (Fin n → α)` with minimum Hamming distance `d` (`1 ≤ d ≤ n`) satisfies
    **`C.card ≤ (Fintype.card α) ^ (n - d + 1)`**! -/
theorem singleton_bound {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (C : Finset (Fin n → α))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hamDist x y) :
    C.card ≤ (Fintype.card α) ^ (n - d + 1) := by
  let k := n - d + 1
  let proj : (Fin n → α) → (Fin k → α) := fun c i => c ⟨i.val, by omega⟩
  have hinj : Set.InjOn proj (C : Set (Fin n → α)) := by
    intro x hx y hy hpxy
    by_contra hne
    have hge : d ≤ hamDist x y := hdist x hx y hy hne
    have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ y i) ⊆
        Finset.univ.filter (fun i : Fin n => k ≤ i.val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      push Not at hlt
      have heq := congrFun hpxy ⟨i.val, hlt⟩
      exact hi heq
    have hcard_hi : (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card ≤ d - 1 := by
      let f : Fin n → ℕ := fun i => i.val - k
      have hsub2 : (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).image f ⊆
          Finset.range (d - 1) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range, f]
        omega
      have hinj2 : Set.InjOn f (Finset.univ.filter (fun i : Fin n => k ≤ i.val) : Set (Fin n)) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        ext
        simp only [f] at hij
        omega
      calc (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card
          = ((Finset.univ.filter (fun i : Fin n => k ≤ i.val)).image f).card :=
              (Finset.card_image_of_injOn hinj2).symm
        _ ≤ (Finset.range (d - 1)).card := Finset.card_le_card hsub2
        _ = d - 1 := Finset.card_range (d - 1)
    have hle : hamDist x y ≤ d - 1 := le_trans (Finset.card_le_card hsub) hcard_hi
    omega
  calc C.card
      ≤ (Finset.univ : Finset (Fin k → α)).card :=
        Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card (Fin k → α) := Finset.card_univ
    _ = (Fintype.card α) ^ k := by rw [Fintype.card_fun, Fintype.card_fin]

/-- **Hamming Sphere-Packing Bound (BSTJ 1950)**:
    for ANY code `C : Finset (Fin n → α)` with minimum Hamming distance `≥ 2 * t + 1`:
    1. the radius-`t` Hamming balls `hamBall c t` (`c ∈ C`) are pairwise disjoint;
    2. **`∑ c ∈ C, (hamBall c t).card ≤ (Fintype.card α) ^ n`**;
    3. if every ball has size `≥ V`, then **`C.card * V ≤ (Fintype.card α) ^ n`**! -/
theorem hamming_sphere_packing_bound {α : Type*} [Fintype α] [DecidableEq α] {n t V : ℕ}
    (C : Finset (Fin n → α))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hamDist x y)
    (hvol : ∀ c ∈ C, V ≤ (hamBall c t).card) :
    (∑ c ∈ C, (hamBall c t).card) ≤ (Fintype.card α) ^ n ∧
    C.card * V ≤ (Fintype.card α) ^ n := by
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α)) (fun c => hamBall c t) := by
    intro x hx y hy hne
    change Disjoint (hamBall x t) (hamBall y t)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
    have hxy := hdist x hx y hy hne
    have htri := hamDist_triangle x y z
    rw [hamDist_symm z y] at htri
    omega
  have hsum : (∑ c ∈ C, (hamBall c t).card) ≤ (Fintype.card α) ^ n := by
    calc (∑ c ∈ C, (hamBall c t).card)
        = (C.biUnion (fun c => hamBall c t)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n → α)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card α) ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hmul : C.card * V ≤ ∑ c ∈ C, (hamBall c t).card := by
    calc C.card * V = ∑ _c ∈ C, V := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ C, (hamBall c t).card := Finset.sum_le_sum hvol
  exact ⟨hsum, le_trans hmul hsum⟩

/-! ### Section 2: Kraft's Inequality for Binary Prefix-Free Codes (1949) -/

/-- MSB-first integer value of a binary codeword `w : List Bool`. -/
def msbAcc : ℕ → List Bool → ℕ
  | acc, [] => acc
  | acc, b :: bs => msbAcc (2 * acc + if b then 1 else 0) bs

/-- MSB-first binary value `msbVal w ∈ [0, 2^w.length)`. -/
def msbVal (w : List Bool) : ℕ := msbAcc 0 w

private lemma msbAcc_eq : ∀ (w : List Bool) (acc : ℕ),
    msbAcc acc w = acc * 2 ^ w.length + msbAcc 0 w
  | [], acc => by simp [msbAcc]
  | b :: bs, acc => by
      simp only [msbAcc, List.length_cons, Nat.mul_zero, Nat.zero_add]
      rw [msbAcc_eq bs (2 * acc + if b then 1 else 0), msbAcc_eq bs (if b then 1 else 0)]
      ring

private lemma msbVal_lt : ∀ w : List Bool, msbVal w < 2 ^ w.length
  | [] => by simp [msbVal, msbAcc]
  | b :: bs => by
      unfold msbVal
      simp only [msbAcc, List.length_cons, Nat.mul_zero, Nat.zero_add]
      rw [msbAcc_eq bs (if b then 1 else 0)]
      have ih := msbVal_lt bs
      unfold msbVal at ih
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [pow_succ'] <;> omega

private lemma msbVal_inj_same_length :
    ∀ (u v : List Bool), u.length = v.length → msbVal u = msbVal v → u = v
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | b1 :: t1, b2 :: t2, hlen, hval => by
      have hlen' : t1.length = t2.length := by simpa using hlen
      unfold msbVal at hval
      simp only [msbAcc, Nat.mul_zero, Nat.zero_add] at hval
      rw [msbAcc_eq t1 (if b1 then 1 else 0), msbAcc_eq t2 (if b2 then 1 else 0), hlen'] at hval
      have ht1 := msbVal_lt t1
      have ht2 := msbVal_lt t2
      unfold msbVal at ht1 ht2
      rw [hlen'] at ht1
      have hb : b1 = b2 := by
        cases b1 <;> cases b2
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] at hval; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] at hval; omega
        · rfl
      subst hb
      have htail_val : msbVal t1 = msbVal t2 := by
        unfold msbVal; omega
      rw [msbVal_inj_same_length t1 t2 hlen' htail_val]

private lemma msbVal_append : ∀ (u v : List Bool),
    msbVal (u ++ v) = msbVal u * 2 ^ v.length + msbVal v
  | u, v => by
      have happ : ∀ (a b : List Bool) (acc : ℕ), msbAcc acc (a ++ b) = msbAcc (msbAcc acc a) b := by
        intro a
        induction a with
        | nil => intro b acc; rfl
        | cons x xs ih => intro b acc; simp only [List.cons_append, msbAcc]; exact ih b _
      unfold msbVal
      rw [happ u v 0, msbAcc_eq v (msbAcc 0 u)]

/-- Descendant interval of binary word `w` inside `[0, 2^L)`. -/
def kraftInterval (L : ℕ) (w : List Bool) : Finset ℕ :=
  Finset.Ico (msbVal w * 2 ^ (L - w.length)) ((msbVal w + 1) * 2 ^ (L - w.length))

/-- **Kraft's Inequality for Binary Prefix-Free Codes (Kraft 1949 / McMillan 1956)**:
    for ANY finite prefix-free binary code `C : Finset (List Bool)` with maximum length `L`
    (`∀ w ∈ C, w.length ≤ L`):
    1. **`∑ w ∈ C, 2 ^ (L - w.length) ≤ 2 ^ L`**, AND
    2. **`∑ w ∈ C, ((1 : ℚ) / 2) ^ w.length ≤ 1`**! -/
theorem kraft_inequality (L : ℕ) (C : Finset (List Bool))
    (hlen : ∀ w ∈ C, w.length ≤ L)
    (hpref : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ u <+: v) :
    (∑ w ∈ C, 2 ^ (L - w.length)) ≤ 2 ^ L ∧
    (∑ w ∈ C, ((1 : ℚ) / 2) ^ w.length) ≤ 1 := by
  have hsub_range : ∀ w ∈ C, kraftInterval L w ⊆ Finset.range (2 ^ L) := by
    intro w hw x hx
    simp only [kraftInterval, Finset.mem_Ico] at hx
    simp only [Finset.mem_range]
    have hlt := msbVal_lt w
    have hle := hlen w hw
    have hpow : 2 ^ w.length * 2 ^ (L - w.length) = 2 ^ L := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have h1 : (msbVal w + 1) * 2 ^ (L - w.length) ≤ 2 ^ w.length * 2 ^ (L - w.length) :=
      Nat.mul_le_mul_right _ hlt
    omega
  have hdisj : Set.PairwiseDisjoint (C : Set (List Bool)) (kraftInterval L) := by
    intro u hu v hv hne
    change Disjoint (kraftInterval L u) (kraftInterval L v)
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [kraftInterval, Finset.mem_Ico] at hxu hxv
    have hlu := hlen u hu
    have hlv := hlen v hv
    have hdiv_u : x / 2 ^ (L - u.length) = msbVal u := by
      have hpos : 0 < 2 ^ (L - u.length) := by positivity
      have h1 : msbVal u ≤ x / 2 ^ (L - u.length) :=
        (Nat.le_div_iff_mul_le hpos).mpr hxu.1
      have h2 : x / 2 ^ (L - u.length) < msbVal u + 1 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr hxu.2
      omega
    -- Handle both length orderings cleanly
    have hprefix_of_le : ∀ (a b : List Bool), a.length ≤ b.length → b.length ≤ L →
        x / 2 ^ (L - a.length) = msbVal a → x / 2 ^ (L - b.length) = msbVal b → a <+: b := by
      intro a b hab hbL hda hdb
      have htake_len : (b.take a.length).length = a.length := List.length_take_of_le hab
      have hsplit : b = b.take a.length ++ b.drop a.length := (List.take_append_drop a.length b).symm
      have hdrop_len : (b.drop a.length).length = b.length - a.length := List.length_drop
      have hmsb_b : msbVal b = msbVal (b.take a.length) * 2 ^ (b.length - a.length) + msbVal (b.drop a.length) := by
        conv_lhs => rw [hsplit]
        rw [msbVal_append, hdrop_len]
      have hmsb_div : msbVal b / 2 ^ (b.length - a.length) = msbVal (b.take a.length) := by
        have hpos : 0 < 2 ^ (b.length - a.length) := by positivity
        have hrem : msbVal (b.drop a.length) < 2 ^ (b.length - a.length) := by
          rw [← hdrop_len]; exact msbVal_lt _
        rw [hmsb_b, mul_comm (msbVal (b.take a.length)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, add_zero]
      have hpow_split : L - a.length = (L - b.length) + (b.length - a.length) := by omega
      have hxa : x / 2 ^ (L - a.length) = msbVal (b.take a.length) := by
        rw [hpow_split, pow_add, ← Nat.div_div_eq_div_mul, hdb, hmsb_div]
      have heq_msb : msbVal a = msbVal (b.take a.length) := hda.symm.trans hxa
      have heq_list : a = b.take a.length := msbVal_inj_same_length a (b.take a.length) htake_len.symm heq_msb
      exact ⟨b.drop a.length, by rw [heq_list, htake_len, ← hsplit]⟩
    have hdiv_v : x / 2 ^ (L - v.length) = msbVal v := by
      have hpos : 0 < 2 ^ (L - v.length) := by positivity
      have h1 : msbVal v ≤ x / 2 ^ (L - v.length) := (Nat.le_div_iff_mul_le hpos).mpr hxv.1
      have h2 : x / 2 ^ (L - v.length) < msbVal v + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hxv.2
      omega
    by_cases huv : u.length ≤ v.length
    · exact hpref u hu v hv hne (hprefix_of_le u v huv hlv hdiv_u hdiv_v)
    · exact hpref v hv u hu (Ne.symm hne) (hprefix_of_le v u (by omega) hlu hdiv_v hdiv_u)
  have hcard_int : ∀ w : List Bool, (kraftInterval L w).card = 2 ^ (L - w.length) := by
    intro w
    unfold kraftInterval
    rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  have hint : (∑ w ∈ C, 2 ^ (L - w.length)) ≤ 2 ^ L := by
    calc (∑ w ∈ C, 2 ^ (L - w.length))
        = ∑ w ∈ C, (kraftInterval L w).card := by
            refine Finset.sum_congr rfl fun w _ => (hcard_int w).symm
      _ = (C.biUnion (kraftInterval L)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.range (2 ^ L)).card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub_range)
      _ = 2 ^ L := Finset.card_range (2 ^ L)
  refine ⟨hint, ?_⟩
  have hq_pos : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
  have hq_sum : (∑ w ∈ C, ((1 : ℚ) / 2) ^ w.length) * (2 : ℚ) ^ L =
      ((∑ w ∈ C, 2 ^ (L - w.length) : ℕ) : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hle := hlen w hw
    have hpow : (2 : ℚ) ^ L = (2 : ℚ) ^ w.length * (2 : ℚ) ^ (L - w.length) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    norm_cast
  have hq_le : ((∑ w ∈ C, 2 ^ (L - w.length) : ℕ) : ℚ) ≤ (2 : ℚ) ^ L := by
    exact_mod_cast hint
  nlinarith

end CodingBoundsKraft
