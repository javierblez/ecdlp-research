import Mathlib

/-!
# Plotkin Binary Coding Bound (1960), Burrows-Wheeler Transform LF-Mapping Theorem (1994),
# & Newton Divided-Difference Interpolation in Lean 4 + Mathlib

Self-contained machine-checked formalization of three classic coding-theory, compression,
and numerical-algebra theorems:

1. **Plotkin Bound (Plotkin, IEEE TIT 1960)**:
   - **Exact Double-Counting Plotkin Bound (`plotkin_bound`)**:
     for ANY binary code `C : Finset (Fin n → Bool)` with minimum Hamming distance `d`:
     1. **`2 * d * C.card * (C.card - 1) ≤ n * C.card ^ 2`**, AND
     2. whenever `n < 2 * d`, **`(2 * d - n) * C.card ≤ 2 * d`** (the classic Plotkin ceiling
        `|C| ≤ ⌊2 * d / (2 * d - n)⌋`)!

2. **Burrows-Wheeler Transform (Burrows-Wheeler, SRC Report 124, 1994)**:
   - **Cyclic-Shift Exact Bijection (`bwt_cyclic_shift_bijection`)**:
     on `Fin (n + 1) → α`, left cyclic shift `cycLeft` and right cyclic shift `cycRight` are
     exact two-sided inverses, mapping last character `L` to first character `F`.
   - **BWT LF-Mapping Relative-Order Preservation (`bwt_lf_order_preserving`)**:
     for any linearly ordered alphabet `[LinearOrder α]`, if two rotations `r1, r2 : Fin (n + 1) → α`
     share the same last character `r1 ⟨n, _⟩ = r2 ⟨n, _⟩` and `r1` precedes `r2` at their earliest
     differing index `k < n`, then `cycRight r1` and `cycRight r2` share the same first character
     `F` AND `cycRight r1` precedes `cycRight r2` at their earliest differing index `k + 1`!

3. **Newton Divided-Difference Interpolation**:
   - **Exact 3-Node Divided-Difference Interpolation (`newton_divided_diff_exact`)**:
     over ANY `[Field F]` and pairwise distinct nodes `x0, x1, x2 : F`, the Newton divided-difference
     quadratic `P(x) = y0 + d01*(x - x0) + d012*(x - x0)*(x - x1)` passes through ALL THREE nodes
     `P(x0) = y0 ∧ P(x1) = y1 ∧ P(x2) = y2`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace BWTPlotkinNewton

/-! ### Section 1: Plotkin Binary Coding Bound (1960) -/

/-- Binary Hamming distance on `Fin n → Bool`. -/
def binHamDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

private lemma col_diff_pairs_le {n : ℕ} (C : Finset (Fin n → Bool)) (j : Fin n) :
    2 * (∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then 1 else 0) ≤ C.card ^ 2 := by
  let C0 := C.filter (fun x => x j = false)
  let C1 := C.filter (fun x => x j = true)
  have hpart : C0.card + C1.card = C.card := by
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1
      rw [h0] at h1
      exact Bool.false_ne_true h1
    have hunion : C0 ∪ C1 = C := by
      ext x
      simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; cases hxj : x j <;> simp [hx]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcount : ∑ x ∈ C, ∑ y ∈ C, (if x j ≠ y j then (1 : ℕ) else 0) = 2 * (C0.card * C1.card) := by
    have hinner : ∀ x ∈ C,
        (∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0) =
          if x j = false then C1.card else C0.card := by
      intro x _
      cases hxj : x j
      · simp only [↓reduceIte]
        calc (∑ y ∈ C, if false ≠ y j then (1 : ℕ) else 0)
            = (C.filter (fun y => false ≠ y j)).card := by rw [Finset.sum_boole, Nat.cast_id]
          _ = C1.card := by
              congr 1; ext y; simp only [C1, Finset.mem_filter]
              cases y j <;> simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        calc (∑ y ∈ C, if true ≠ y j then (1 : ℕ) else 0)
            = (C.filter (fun y => true ≠ y j)).card := by rw [Finset.sum_boole, Nat.cast_id]
          _ = C0.card := by
              congr 1; ext y; simp only [C0, Finset.mem_filter]
              cases y j <;> simp
    rw [Finset.sum_congr rfl hinner]
    have hsplit : (∑ x ∈ C, if x j = false then C1.card else C0.card) =
        C0.card * C1.card + C1.card * C0.card := by
      rw [← Finset.sum_filter_add_sum_filter_not C (fun x => x j = false)]
      have h1 : (∑ x ∈ C.filter (fun x => x j = false), if x j = false then C1.card else C0.card) =
          C0.card * C1.card := by
        have hc : ∀ x ∈ C0, (if x j = false then C1.card else C0.card) = C1.card := by
          intro x hx; simp only [C0, Finset.mem_filter] at hx; simp [hx.2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      have h2 : (∑ x ∈ C.filter (fun x => ¬ x j = false), if x j = false then C1.card else C0.card) =
          C1.card * C0.card := by
        have hnot : C.filter (fun x => ¬ x j = false) = C1 := by
          ext x; simp only [C1, Finset.mem_filter]; cases x j <;> simp
        rw [hnot]
        have hc : ∀ x ∈ C1, (if x j = false then C1.card else C0.card) = C0.card := by
          intro x hx; simp only [C1, Finset.mem_filter] at hx; simp [hx.2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      rw [h1, h2]
    rw [hsplit]
    ring
  rw [hcount, ← hpart]
  -- 4 * a * b ≤ (a + b)^2 via (a - b)^2 ≥ 0 in ℤ
  zify
  nlinarith [sq_nonneg ((C0.card : ℤ) - (C1.card : ℤ))]

/-- **Plotkin Binary Coding Bound (IEEE TIT 1960)**:
    for ANY binary code `C : Finset (Fin n → Bool)` with minimum Hamming distance `d`:
    1. **`2 * d * C.card * (C.card - 1) ≤ n * C.card ^ 2`**, AND
    2. whenever `n < 2 * d`, **`(2 * d - n) * C.card ≤ 2 * d`**! -/
theorem plotkin_bound {n d : ℕ} (C : Finset (Fin n → Bool))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ binHamDist x y) :
    2 * d * C.card * (C.card - 1) ≤ n * C.card ^ 2 ∧
    (n < 2 * d → (2 * d - n) * C.card ≤ 2 * d) := by
  have hlb : C.card * (C.card - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, binHamDist x y := by
    have hinner : ∀ x ∈ C, (C.card - 1) * d ≤ ∑ y ∈ C, binHamDist x y := by
      intro x hx
      have h1 : ∑ y ∈ C.erase x, d ≤ ∑ y ∈ C.erase x, binHamDist x y :=
        Finset.sum_le_sum fun y hy => hdist x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have h2 : ∑ y ∈ C.erase x, binHamDist x y ≤ ∑ y ∈ C, binHamDist x y :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset x C)
      have hcard : (C.erase x).card = C.card - 1 := Finset.card_erase_of_mem hx
      rw [Finset.sum_const, hcard, smul_eq_mul] at h1
      exact le_trans h1 h2
    calc C.card * (C.card - 1) * d
        = ∑ _x ∈ C, (C.card - 1) * d := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ x ∈ C, ∑ y ∈ C, binHamDist x y := Finset.sum_le_sum hinner
  have hswap : ∑ x ∈ C, ∑ y ∈ C, binHamDist x y =
      ∑ j : Fin n, ∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0 := by
    have hdist_eq : ∀ x y : Fin n → Bool,
        binHamDist x y = ∑ j : Fin n, if x j ≠ y j then (1 : ℕ) else 0 := by
      intro x y
      unfold binHamDist
      rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hdist_eq]
    calc (∑ x ∈ C, ∑ y ∈ C, ∑ j : Fin n, if x j ≠ y j then (1 : ℕ) else 0)
        = ∑ x ∈ C, ∑ j : Fin n, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0 :=
            Finset.sum_comm
  have hub : 2 * (∑ x ∈ C, ∑ y ∈ C, binHamDist x y) ≤ n * C.card ^ 2 := by
    rw [hswap, Finset.mul_sum]
    calc (∑ j : Fin n, 2 * ∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0)
        ≤ ∑ _j : Fin n, C.card ^ 2 := Finset.sum_le_sum fun j _ => col_diff_pairs_le C j
      _ = n * C.card ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmain : 2 * d * C.card * (C.card - 1) ≤ n * C.card ^ 2 := by
    have hmul : 2 * (C.card * (C.card - 1) * d) ≤ 2 * (∑ x ∈ C, ∑ y ∈ C, binHamDist x y) :=
      Nat.mul_le_mul_left 2 hlb
    have hcomm : 2 * d * C.card * (C.card - 1) = 2 * (C.card * (C.card - 1) * d) := by ring
    rw [hcomm]
    exact le_trans hmul hub
  refine ⟨hmain, fun hlt => ?_⟩
  by_cases hC0 : C.card = 0
  · simp [hC0]
  · have hCpos : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
    zify [hCpos, le_of_lt hlt] at hmain ⊢
    nlinarith

/-! ### Section 2: Burrows-Wheeler Transform (1994) Cyclic-Shift & LF-Mapping Theorem -/

/-- Right cyclic rotation on `Fin (n + 1) → α`: moves the last character `r n` to index `0`. -/
def cycRight {α : Type*} {n : ℕ} (r : Fin (n + 1) → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then r ⟨n, Nat.lt_succ_self n⟩ else r ⟨i.val - 1, by omega⟩

/-- Left cyclic rotation on `Fin (n + 1) → α`: moves index `0` to the last position `n`. -/
def cycLeft {α : Type*} {n : ℕ} (r : Fin (n + 1) → α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then r ⟨i.val + 1, by omega⟩ else r ⟨0, Nat.zero_lt_succ n⟩

/-- **BWT Cyclic-Shift Exact Two-Sided Bijection**:
    `cycLeft` and `cycRight` are exact two-sided inverses on `Fin (n + 1) → α`,
    and `cycRight r 0 = r n` (mapping last column `L` to first column `F`)! -/
theorem bwt_cyclic_shift_bijection {α : Type*} {n : ℕ} (r : Fin (n + 1) → α) :
    cycLeft (cycRight r) = r ∧ cycRight (cycLeft r) = r ∧
    cycRight r ⟨0, Nat.zero_lt_succ n⟩ = r ⟨n, Nat.lt_succ_self n⟩ := by
  refine ⟨?_, ?_, by simp [cycRight]⟩
  · funext i
    unfold cycLeft cycRight
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      have hne : i.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      congr 1
    · simp only [hi, ↓reduceDIte]
      have hieq : i.val = n := by omega
      congr 1; ext; exact hieq.symm
  · funext i
    unfold cycRight cycLeft
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      have hnot : ¬ n < n := Nat.lt_irrefl n
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; exact hi0.symm
    · simp only [hi0, ↓reduceDIte]
      have hlt : i.val - 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

/-- **Burrows-Wheeler Transform (1994) LF-Mapping Relative-Order Preservation Theorem**:
    if two rotations `r1, r2 : Fin (n + 1) → α` have the SAME last character (`L`-column match:
    `r1 n = r2 n`) and `r1` precedes `r2` lexicographically at earliest differing position `k < n`
    (`∀ j < k, r1 j = r2 j` and `r1 k < r2 k`), then `cycRight r1` and `cycRight r2` have the
    SAME first character (`F`-column match) AND `cycRight r1` precedes `cycRight r2` at earliest
    differing position `k + 1`! -/
theorem bwt_lf_order_preserving {α : Type*} [LinearOrder α] {n : ℕ}
    (r1 r2 : Fin (n + 1) → α) (k : ℕ) (hk : k < n)
    (hlast : r1 ⟨n, Nat.lt_succ_self n⟩ = r2 ⟨n, Nat.lt_succ_self n⟩)
    (heq_pref : ∀ (j : ℕ) (hj : j < k), r1 ⟨j, by omega⟩ = r2 ⟨j, by omega⟩)
    (hlt_k : r1 ⟨k, by omega⟩ < r2 ⟨k, by omega⟩) :
    (∀ (j : ℕ) (hj : j < k + 1), cycRight r1 ⟨j, by omega⟩ = cycRight r2 ⟨j, by omega⟩) ∧
    cycRight r1 ⟨k + 1, by omega⟩ < cycRight r2 ⟨k + 1, by omega⟩ := by
  constructor
  · intro j hj
    unfold cycRight
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceDIte]
      exact hlast
    · simp only [hj0, ↓reduceDIte]
      exact heq_pref (j - 1) (by omega)
  · unfold cycRight
    have hne : k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    exact hlt_k

/-! ### Section 3: Newton Divided-Difference Interpolation -/

/-- **Newton 3-Node Divided-Difference Interpolation Exactness**:
    over ANY `[Field F]` and pairwise distinct nodes `x0, x1, x2 : F`, the Newton quadratic
    `P(x) = y0 + d01 * (x - x0) + d012 * (x - x0) * (x - x1)` evaluates to EXACTLY
    `(y0, y1, y2)` at `(x0, x1, x2)`! -/
theorem newton_divided_diff_exact {F : Type*} [Field F]
    (x0 x1 x2 y0 y1 y2 : F)
    (h01 : x1 - x0 ≠ 0) (h12 : x2 - x1 ≠ 0) (h02 : x2 - x0 ≠ 0) :
    let d01 := (y1 - y0) / (x1 - x0)
    let d12 := (y2 - y1) / (x2 - x1)
    let d012 := (d12 - d01) / (x2 - x0)
    let P := fun x : F => y0 + d01 * (x - x0) + d012 * (x - x0) * (x - x1)
    P x0 = y0 ∧ P x1 = y1 ∧ P x2 = y2 := by
  intro d01 d12 d012 P
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [P]; ring
  · dsimp only [P, d01]
    field_simp [h01]
    ring
  · dsimp only [P, d012, d12, d01]
    field_simp [h01, h12, h02]
    ring

end BWTPlotkinNewton
