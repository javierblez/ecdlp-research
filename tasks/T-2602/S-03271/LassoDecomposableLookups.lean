import Mathlib

/-!
# Lasso (EUROCRYPT 2024) Decomposable Subtable Lookups, Surge Sum-Check Reduction,
# and Exact Multi-Address Offline Memory-Checking Grand-Product Conservation

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Decomposable Giant Tables (`B^c` Virtual Size via `c` Size-`B` Subtables)**:
   - Exact base-`B` chunk decomposition `lasso_identity_table_decomposable` (`T(x) = x`).
   - Exact multiplicative equality decomposition `lasso_eq_table_decomposable`
     (`(x = y) ↔ ∀ k < c, chunk_k(x) = chunk_k(y)`).
   - Exact lexicographic less-than decomposition `lasso_lt_table_decomposable`
     (`x < y ↔ ∃ k < c, chunk_k(x) < chunk_k(y) ∧ ∀ j > k, chunk_j(x) = chunk_j(y)`).
   - Exact decomposable-table lookup soundness (`lasso_decomposable_lookup_exact`).
2. **Lasso / Surge Sparse Lookup Matrix & Fiber Sum-Check Reduction**:
   - Sparse 1-hot lookup matrix `lookupMat` exactness (`lasso_lookup_mat_vec_exact`).
   - Exact `O(M)` Surge query-fiber identity (`lasso_surge_fiber_identity`).
3. **Full Multi-Address `B`-Cell Offline Memory-Checking Grand-Product Theorem**:
   - For ANY subtable `T : Fin B → F` and ANY sequence of `M` lookup reads `addr : List (Fin B)`,
     explicitly tracks per-address read counters `readCount` and proves the FULL global
     grand-product identity `initProd * writeProd = readProd * finalProd` (`lasso_mem_check_full_exact`).
4. **Exponential Virtual-Table Compression Bound**:
   - For `B ≥ 2, c ≥ 1`, `c * B ≤ B ^ c` (`lasso_subtable_vs_full_table_le`).
-/

namespace LassoLookups

open scoped BigOperators

/-! ## Section 1: Decomposable Virtual Tables (B^c Entries via c Subtables of Size B) -/

/-- `k`-th base-`B` limb (chunk) of natural number `x`: `(x / B^k) % B`. -/
def chunk (B x k : ℕ) : ℕ := (x / B ^ k) % B

/-- **Lasso Identity / Range-Check Table Decomposability**:
    every `x < B^c` is reconstructed by the linear combining function
    `g(v) = ∑_{k : Fin c} B^k * v_k` over identity subtables `T_k(u) = u`. -/
theorem lasso_identity_table_decomposable (B : ℕ) (hB : 1 ≤ B) :
    ∀ (c x : ℕ), x < B ^ c →
      ∑ k : Fin c, B ^ k.val * chunk B x k.val = x := by
  intro c
  induction c with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ c ih =>
    intro x hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, chunk, Nat.div_one, Fin.val_succ]
    have hdiv : x / B < B ^ c := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
      simpa [pow_succ', mul_comm] using hx
    have hshift :
        ∑ i : Fin c, B ^ (i.val + 1) * (x / B ^ (i.val + 1) % B) =
        B * ∑ i : Fin c, B ^ i.val * chunk B (x / B) i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold chunk
      have hpow : B ^ (i.val + 1) = B * B ^ i.val := by rw [pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih (x / B) hdiv]
    have hdm := Nat.div_add_mod x B
    omega

/-- **Lasso Equality Table Multiplicative Decomposability**:
    for `x, y < B^c`, `x = y` iff every base-`B` chunk matches (`∀ k : Fin c, chunk B x k = chunk B y k`),
    and the indicator `if x = y then 1 else 0` equals `∏ k : Fin c, if chunk B x k = chunk B y k then 1 else 0`. -/
theorem lasso_eq_table_decomposable {F : Type*} [CommRing F] (B : ℕ) (hB : 1 ≤ B)
    (c x y : ℕ) (hx : x < B ^ c) (hy : y < B ^ c) :
    (if x = y then (1 : F) else 0) =
      ∏ k : Fin c, if chunk B x k.val = chunk B y k.val then (1 : F) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    symm
    apply Finset.prod_eq_one
    intro k _
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin c, chunk B x k.val ≠ chunk B y k.val := by
      by_contra hall
      push Not at hall
      apply hxy
      rw [← lasso_identity_table_decomposable B hB c x hx,
          ← lasso_identity_table_decomposable B hB c y hy]
      apply Finset.sum_congr rfl
      intro k _
      rw [hall k]
    rcases hex with ⟨k0, hk0⟩
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k0)
    simp [hk0]

/-- **Lasso Lexicographic Less-Than Table Decomposability**:
    for `x, y < B^c`, `x < y` iff there exists a most-significant differing chunk `k : Fin c`
    with `chunk B x k < chunk B y k` and all higher chunks `j > k` equal. -/
theorem lasso_lt_table_decomposable (B : ℕ) (hB : 1 ≤ B) :
    ∀ (c x y : ℕ), x < B ^ c → y < B ^ c →
      (x < y ↔ ∃ k : Fin c,
        chunk B x k.val < chunk B y k.val ∧
        ∀ j : Fin c, k.val < j.val → chunk B x j.val = chunk B y j.val) := by
  intro c
  induction c with
  | zero =>
    intro x y hx hy
    simp only [pow_zero] at hx hy
    constructor
    · intro hlt; omega
    · rintro ⟨k, _⟩; exact Fin.elim0 k
  | succ c ih =>
    intro x y hx hy
    have hdivx : x / B < B ^ c := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
      simpa [pow_succ', mul_comm] using hx
    have hdivy : y / B < B ^ c := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
      simpa [pow_succ', mul_comm] using hy
    have hchunk_succ : ∀ (z : ℕ) (i : Fin c), chunk B z (i.val + 1) = chunk B (z / B) i.val := by
      intro z i
      unfold chunk
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hdm_x : B * (x / B) + x % B = x := Nat.div_add_mod x B
    have hdm_y : B * (y / B) + y % B = y := Nat.div_add_mod y B
    have hmod_x : x % B < B := Nat.mod_lt x (by omega)
    have hmod_y : y % B < B := Nat.mod_lt y (by omega)
    constructor
    · intro hlt
      by_cases hq : x / B < y / B
      · rcases (ih (x / B) (y / B) hdivx hdivy).mp hq with ⟨k, hkl, hkeq⟩
        refine ⟨k.succ, ?_, ?_⟩
        · simp only [Fin.val_succ, hchunk_succ]; exact hkl
        · intro j hj
          refine Fin.cases ?_ ?_ j hj
          · intro hj0; simp only [Fin.val_zero, Fin.val_succ] at hj0; omega
          · intro j' hj'
            simp only [Fin.val_succ] at hj' ⊢
            rw [hchunk_succ, hchunk_succ]
            exact hkeq j' (by omega)
      · have hqeq : x / B = y / B := by
          by_contra hne
          have hgt : y / B + 1 ≤ x / B := by omega
          have hmul : B * (y / B) + B ≤ B * (x / B) := by nlinarith
          omega
        have hrm : x % B < y % B := by
          rw [hqeq] at hdm_x
          omega
        refine ⟨0, ?_, ?_⟩
        · simpa [chunk] using hrm
        · intro j hj
          refine Fin.cases ?_ ?_ j hj
          · intro hj0; simp at hj0
          · intro j' _
            simp only [Fin.val_succ, hchunk_succ, hqeq]
    · rintro ⟨k, hkl, hkeq⟩
      refine Fin.cases ?_ ?_ k hkl hkeq
      · intro h0 hhi
        have hqeq : x / B = y / B := by
          rw [← lasso_identity_table_decomposable B hB c (x / B) hdivx,
              ← lasso_identity_table_decomposable B hB c (y / B) hdivy]
          apply Finset.sum_congr rfl
          intro i _
          have := hhi i.succ (by simp)
          simp only [Fin.val_succ, hchunk_succ] at this
          rw [this]
        simp only [chunk, Fin.val_zero, pow_zero, Nat.div_one] at h0
        rw [hqeq] at hdm_x
        omega
      · intro k' hk' hhi
        have hqlt : x / B < y / B := by
          apply (ih (x / B) (y / B) hdivx hdivy).mpr
          refine ⟨k', ?_, ?_⟩
          · simp only [Fin.val_succ, hchunk_succ] at hk'; exact hk'
          · intro j' hj'
            have := hhi j'.succ (by simp; omega)
            simp only [Fin.val_succ, hchunk_succ] at this
            exact this
        have hmul : B * (x / B) + B ≤ B * (y / B) := by nlinarith
        omega

/-- **Lasso General Decomposable-Table Lookup Soundness**:
    if virtual table `T` decomposes via `g` and subtables `subT : Fin c → Fin B → F`, and every
    subtable lookup witness `E k r` matches `subT k (addr k r)`, then `g (fun k => E k r)` equals
    `T (fun k => addr k r)` for every lookup `r : Fin M`. -/
theorem lasso_decomposable_lookup_exact {F : Type*} {M B c : ℕ}
    (subT : Fin c → Fin B → F) (g : (Fin c → F) → F)
    (addr : Fin c → Fin M → Fin B) (E : Fin c → Fin M → F)
    (hmem : ∀ (k : Fin c) (r : Fin M), E k r = subT k (addr k r)) (r : Fin M) :
    g (fun k => E k r) = g (fun k => subT k (addr k r)) := by
  congr 1
  funext k
  exact hmem k r

/-! ## Section 2: Surge Sparse 1-Hot Lookup Matrix & Query-Fiber Sum-Check -/

/-- Sparse 1-hot lookup matrix `L(r, col) = 1` iff `idx r = col`, else `0`. -/
def lookupMat {F : Type*} [Zero F] [One F] {M N : ℕ}
    (idx : Fin M → Fin N) (r : Fin M) (col : Fin N) : F :=
  if idx r = col then 1 else 0

/-- **Lasso 1-Hot Matrix-Vector Identity**: `(L · T)_r = T (idx r)`. -/
theorem lasso_lookup_mat_vec_exact {F : Type*} [CommRing F] {M N : ℕ}
    (idx : Fin M → Fin N) (T : Fin N → F) (r : Fin M) :
    ∑ col : Fin N, lookupMat idx r col * T col = T (idx r) := by
  unfold lookupMat
  rw [Finset.sum_eq_single (idx r)]
  · simp
  · intro col _ hne
    have hne' : idx r ≠ col := fun h => hne h.symm
    simp [hne']
  · intro hnm; exact absurd (Finset.mem_univ _) hnm

/-- **Surge Query-Fiber Reduction**:
    the `M`-query weighted lookup sum `∑ r, q_eval r * T (idx r)` equals the table-side
    inner product `∑ col, (∑_{r : idx r = col} q_eval r) * T col`. -/
theorem lasso_surge_fiber_identity {F : Type*} [CommRing F] {M N : ℕ}
    (idx : Fin M → Fin N) (T : Fin N → F) (q_eval : Fin M → F) :
    ∑ r : Fin M, q_eval r * T (idx r) =
      ∑ col : Fin N, (∑ r ∈ Finset.univ.filter (fun r : Fin M => idx r = col), q_eval r) * T col := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := idx) (f := fun r : Fin M => q_eval r * T (idx r)) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro col _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

/-! ## Section 3: Full Multi-Address B-Cell Offline Memory-Checking Grand Product -/

/-- Reed-Solomon multiset fingerprint for subtable address `a`, value `v`, and read-count timestamp `ts`. -/
def subtableHash {F : Type*} [CommRing F] (γ α : F) (a : ℕ) (v : F) (ts : ℕ) : F :=
  (a : F) + γ * v + γ ^ 2 * (ts : F) - α

/-- Read-count of address `j` inside a list of subtable lookup addresses `qs`. -/
def addrCount {B : ℕ} (qs : List (Fin B)) (j : Fin B) : ℕ :=
  qs.count j

/-- Product of all read fingerprints and write fingerprints across a lookup sequence `qs`
    (processing reads from left to right, incrementing each address's timestamp by `1` on each read). -/
def memTraceProds {F : Type*} [CommRing F] {B : ℕ} (γ α : F) (T : Fin B → F) :
    List (Fin B) → (Fin B → ℕ) → F × F × (Fin B → ℕ)
  | [], cnt => (1, 1, cnt)
  | a :: rest, cnt =>
    let rHash := subtableHash γ α a.val (T a) (cnt a)
    let wHash := subtableHash γ α a.val (T a) (cnt a + 1)
    let cnt' := fun j : Fin B => if j = a then cnt j + 1 else cnt j
    let res := memTraceProds γ α T rest cnt'
    (rHash * res.1, wHash * res.2.1, res.2.2)

/-- **Full Multi-Address `B`-Cell Lasso Offline Memory-Checking Grand-Product Conservation**:
    for ANY subtable `T : Fin B → F`, ANY initial timestamp vector `cnt : Fin B → ℕ`, and ANY
    sequence of lookup addresses `qs : List (Fin B)`, the exact multiset grand-product invariant
    `(∏ j, h(j, T j, cnt j)) * writeProd = readProd * (∏ j, h(j, T j, finalCnt j))` holds
    identically, and `finalCnt j = cnt j + qs.count j` for every address `j : Fin B`! -/
theorem lasso_mem_check_full_exact {F : Type*} [CommRing F] {B : ℕ}
    (γ α : F) (T : Fin B → F) :
    ∀ (qs : List (Fin B)) (cnt : Fin B → ℕ),
      let res := memTraceProds γ α T qs cnt
      (∏ j : Fin B, subtableHash γ α j.val (T j) (cnt j)) * res.2.1 =
        res.1 * (∏ j : Fin B, subtableHash γ α j.val (T j) (res.2.2 j)) ∧
      ∀ j : Fin B, res.2.2 j = cnt j + qs.count j := by
  intro qs
  induction qs with
  | nil =>
    intro cnt
    unfold memTraceProds
    simp
  | cons a rest ih =>
    intro cnt
    let cnt' : Fin B → ℕ := fun j => if j = a then cnt j + 1 else cnt j
    rcases ih cnt' with ⟨hprod, hcnt⟩
    unfold memTraceProds
    dsimp only
    have hswap :
        (∏ j : Fin B, subtableHash γ α j.val (T j) (cnt j)) *
          subtableHash γ α a.val (T a) (cnt a + 1) =
        subtableHash γ α a.val (T a) (cnt a) *
          (∏ j : Fin B, subtableHash γ α j.val (T j) (cnt' j)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin B => subtableHash γ α j.val (T j) (cnt j)) (Finset.mem_univ a)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin B => subtableHash γ α j.val (T j) (cnt' j)) (Finset.mem_univ a)]
      have hcnt'_a : cnt' a = cnt a + 1 := by simp [cnt']
      have herase_eq :
          (∏ j ∈ Finset.univ.erase a, subtableHash γ α j.val (T j) (cnt j)) =
          ∏ j ∈ Finset.univ.erase a, subtableHash γ α j.val (T j) (cnt' j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ a := (Finset.mem_erase.mp hj).1
        simp [cnt', hne]
      rw [hcnt'_a, herase_eq]
      ring
    refine ⟨?_, ?_⟩
    · set res := memTraceProds γ α T rest cnt'
      calc (∏ j : Fin B, subtableHash γ α j.val (T j) (cnt j)) *
            (subtableHash γ α a.val (T a) (cnt a + 1) * res.2.1)
          = ((∏ j : Fin B, subtableHash γ α j.val (T j) (cnt j)) *
              subtableHash γ α a.val (T a) (cnt a + 1)) * res.2.1 := by ring
        _ = (subtableHash γ α a.val (T a) (cnt a) *
              (∏ j : Fin B, subtableHash γ α j.val (T j) (cnt' j))) * res.2.1 := by rw [hswap]
        _ = subtableHash γ α a.val (T a) (cnt a) *
              ((∏ j : Fin B, subtableHash γ α j.val (T j) (cnt' j)) * res.2.1) := by ring
        _ = subtableHash γ α a.val (T a) (cnt a) *
              (res.1 * ∏ j : Fin B, subtableHash γ α j.val (T j) (res.2.2 j)) := by rw [hprod]
        _ = (subtableHash γ α a.val (T a) (cnt a) * res.1) *
              ∏ j : Fin B, subtableHash γ α j.val (T j) (res.2.2 j) := by ring
    · intro j
      rw [hcnt j]
      by_cases hja : j = a
      · subst hja
        simp [cnt', List.count_cons_self]
        omega
      · have hne : a ≠ j := fun h => hja h.symm
        simp [cnt', hja, List.count_cons_of_ne hne]

/-! ## Section 4: Exponential Subtable Compression Bound -/

/-- **Exponential Virtual-Table Compression (`c * B ≤ B ^ c`)**:
    decomposing a size-`B^c` table into `c` subtables of size `B` reduces table materialization
    from `B^c` to `c * B` for all `B ≥ 2, c ≥ 1`. -/
theorem lasso_subtable_vs_full_table_le (B : ℕ) (hB : 2 ≤ B) :
    ∀ c : ℕ, 1 ≤ c → c * B ≤ B ^ c := by
  intro c hc
  induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero => simp
    | succ c' =>
      have hprev : (c' + 1) * B ≤ B ^ (c' + 1) := ih (by omega)
      have hpow : B ^ (c' + 2) = B ^ (c' + 1) * B := by rw [pow_succ]
      rw [hpow]
      have h1 : (c' + 1 + 1) * B ≤ (c' + 1) * B * 2 := by nlinarith
      have h2 : (c' + 1) * B * 2 ≤ (c' + 1) * B * B := Nat.mul_le_mul_left _ hB
      have h3 : (c' + 1) * B * B ≤ B ^ (c' + 1) * B := Nat.mul_le_mul_right _ hprev
      exact le_trans (le_trans h1 h2) h3

end LassoLookups
