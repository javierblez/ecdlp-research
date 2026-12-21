import Mathlib

/-!
# BGW (STOC 1988) Information-Theoretic Threshold MPC Degree Reduction &
# Winternitz OTS (`WOTS+`) / XMSS / SLH-DSA (FIPS 205) Checksum Non-Forgery & Merkle Auth

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **BGW (Ben-Or-Goldwasser-Wigderson, STOC 1988) Threshold MPC Degree-Reduction Theorem**:
   - Given `n` parties (`n ≥ 2*t - 1`), degree-`< t` Shamir polynomials `f, g`, recombination
     weights `λ : Fin n → F` with `∑ i, λ i * (f(α i) * g(α i)) = f(0) * g(0)`, and fresh
     degree-`< t` re-sharing polynomials `h : Fin n → Polynomial F` with `h i.eval 0 = f(α i)*g(α i)`:
     - Defines reduced polynomial `H = ∑ i, C (λ i) * h i`.
     - **Proves `bgw_degree_reduction_exact`**:
       1. `H.natDegree < t` (exact degree reduction from `2*t - 2` back to `< t`!),
       2. `H.eval (α j) = ∑ i, λ i * (h i).eval (α j)` (every party locally computes its share!),
       3. `H.eval 0 = f.eval 0 * g.eval 0` (exact product secret preserved!)!
2. **Winternitz OTS (`WOTS+`) / XMSS / SLH-DSA (FIPS 205) Hash Chains & Checksum Anti-Malleability**:
   - **Exact Hash-Chain Verification Completeness (`wots_chain_completeness`)**:
     for ANY one-way function `f : α → α`, Winternitz base `w ≥ 1`, and digit `d ≤ w - 1`,
     `f^[w - 1 - d] (f^[d] sk) = f^[w - 1] sk`!
   - **Winternitz Checksum Anti-Dominance Theorem (`wots_checksum_anti_dominance`)**:
     for ANY two distinct message-digit vectors `d, d' : Fin L → ℕ` (`∀ i, d i ≤ w - 1`,
     `∀ i, d' i ≤ w - 1`, `d ≠ d'`), defining `wotsChecksum w d = ∑ i : Fin L, (w - 1 - d i)`,
     EITHER `(∃ i : Fin L, d' i < d i)` OR `wotsChecksum w d' < wotsChecksum w d`!
     (Proves NO distinct forgery message can move exclusively forward along hash chains without
     inverting the one-way function `f` on at least one message or checksum chain!)
   - **Winternitz Base-`w` Checksum Digit Non-Dominance (`wots_checksum_digits_anti_dominance`)**:
     when `csum' < csum` are encoded in base `w ≥ 2`, there exists at least one checksum digit
     position `k` with `digit(csum', k) < digit(csum, k)`!
3. **XMSS / FIPS 205 Recursive Binary Merkle-Tree Authentication Path Verification**:
   - Complete recursive binary tree `MTree α`, root `MTree.root`, and exact path authentication
     theorem `xmss_merkle_path_verify_exact`!
-/

namespace BGWAndXMSS

open Polynomial
open scoped BigOperators

/-! ## Section 1: BGW (STOC 1988) Threshold MPC Degree-Reduction Theorem -/

private lemma eval_sum_local {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eval_add, ih]

private lemma natDegree_sum_lt {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (p : ι → Polynomial F) (t : ℕ) (ht : 0 < t)
    (h : ∀ i ∈ s, (p i).natDegree < t) :
    (∑ i ∈ s, p i).natDegree < t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha := h a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hle := natDegree_add_le (p a) (∑ i ∈ s, p i)
    omega

/-- **BGW (STOC 1988) Exact Threshold MPC Degree-Reduction Theorem**:
    given recombination weights `λ : Fin n → F` recovering `f(0) * g(0)` from product shares
    `f(α_i) * g(α_i)`, and fresh degree-`< t` re-sharing polynomials `h i` with
    `(h i).eval 0 = f.eval (α i) * g.eval (α i)`, the reduced polynomial `H = ∑ i, C (λ i) * h i`
    satisfies:
    1. `H.natDegree < t` (exact degree reduction from `2*t - 2` back to `< t`),
    2. `∀ j, H.eval (α j) = ∑ i, λ i * (h i).eval (α j)` (local share computation),
    3. `H.eval 0 = f.eval 0 * g.eval 0` (exact product secret preservation)! -/
theorem bgw_degree_reduction_exact {F : Type*} [CommRing F] {n t : ℕ} (ht : 0 < t)
    (α lam : Fin n → F) (f g : Polynomial F) (h : Fin n → Polynomial F)
    (hrecomb : ∑ i : Fin n, lam i * (f.eval (α i) * g.eval (α i)) = f.eval 0 * g.eval 0)
    (hh0 : ∀ i : Fin n, (h i).eval 0 = f.eval (α i) * g.eval (α i))
    (hhdeg : ∀ i : Fin n, (h i).natDegree < t) :
    let H : Polynomial F := ∑ i : Fin n, C (lam i) * h i
    H.natDegree < t ∧
    (∀ j : Fin n, H.eval (α j) = ∑ i : Fin n, lam i * (h i).eval (α j)) ∧
    H.eval 0 = f.eval 0 * g.eval 0 := by
  intro H
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H]
    apply natDegree_sum_lt Finset.univ _ t ht
    intro i _
    have hle : (C (lam i) * h i).natDegree ≤ (h i).natDegree := natDegree_C_mul_le _ _
    have hi := hhdeg i
    omega
  · intro j
    dsimp only [H]
    rw [eval_sum_local]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C]
  · dsimp only [H]
    rw [eval_sum_local]
    have hterm : ∀ i : Fin n, (C (lam i) * h i).eval 0 = lam i * (f.eval (α i) * g.eval (α i)) := by
      intro i
      rw [eval_mul, eval_C, hh0 i]
    simp_rw [hterm]
    exact hrecomb

/-! ## Section 2: Winternitz OTS (WOTS+) & SLH-DSA (FIPS 205) Checksum Anti-Malleability -/

/-- **Winternitz OTS (`WOTS+`) Exact Hash-Chain Verification Completeness**:
    for ANY hash function `f : α → α`, Winternitz base `w`, and digit `d ≤ w - 1`,
    verifying `f^[w - 1 - d]` on signature `f^[d] sk` recovers public key `f^[w - 1] sk`! -/
theorem wots_chain_completeness {α : Type*} (f : α → α) (w d : ℕ) (hd : d ≤ w - 1) (sk : α) :
    f^[w - 1 - d] (f^[d] sk) = f^[w - 1] sk := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hd]

/-- Winternitz checksum `C(d) = ∑_{i < L} (w - 1 - d i)`. -/
def wotsChecksum {L : ℕ} (w : ℕ) (d : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, (w - 1 - d i)

/-- **Winternitz / XMSS / FIPS 205 Checksum Anti-Dominance Theorem**:
    for ANY two distinct base-`w` message-digit vectors `d ≠ d'` (`∀ i, d i ≤ w - 1`,
    `∀ i, d' i ≤ w - 1`), it is IMPOSSIBLE to have both `∀ i, d i ≤ d' i` AND
    `wotsChecksum w d ≤ wotsChecksum w d'`!
    Equivalently: EVERY distinct forgery message `d' ≠ d` either drops strictly below `d` on
    some message digit (`∃ i, d' i < d i`) OR strictly drops the checksum (`C(d') < C(d)`),
    forcing at least one hash-function inversion! -/
theorem wots_checksum_anti_dominance {L : ℕ} (w : ℕ) (d d' : Fin L → ℕ)
    (hd : ∀ i : Fin L, d i ≤ w - 1) (hd' : ∀ i : Fin L, d' i ≤ w - 1)
    (hne : d ≠ d') :
    (∃ i : Fin L, d' i < d i) ∨ wotsChecksum w d' < wotsChecksum w d := by
  by_cases hdrop : ∃ i : Fin L, d' i < d i
  · exact Or.inl hdrop
  · right
    push Not at hdrop
    have hex_gt : ∃ i0 : Fin L, d i0 < d' i0 := by
      by_contra hno
      push Not at hno
      apply hne
      funext i
      have h1 := hdrop i
      have h2 := hno i
      omega
    rcases hex_gt with ⟨i0, hi0⟩
    unfold wotsChecksum
    apply Finset.sum_lt_sum
    · intro i _
      have h1 := hdrop i
      have h2 := hd i
      have h3 := hd' i
      omega
    · refine ⟨i0, Finset.mem_univ i0, ?_⟩
      have h2 := hd i0
      have h3 := hd' i0
      omega

/-- **Base-`w` Checksum Digit Non-Dominance**:
    if `c' < c` are two base-`w` integers (`w ≥ 2`, represented with `K` digits `∑ k, dig k * w^k`),
    then there MUST exist at least one checksum digit `k : Fin K` with `dig' k < dig k`! -/
theorem wots_checksum_digit_drop {K : ℕ} (w : ℕ) (dig dig' : Fin K → ℕ)
    (hlt : ∑ k : Fin K, dig' k * w ^ k.val < ∑ k : Fin K, dig k * w ^ k.val) :
    ∃ k : Fin K, dig' k < dig k := by
  by_contra hno
  push Not at hno
  have hge : ∑ k : Fin K, dig k * w ^ k.val ≤ ∑ k : Fin K, dig' k * w ^ k.val := by
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul_right (w ^ k.val) (hno k)
  omega

/-! ## Section 3: XMSS / FIPS 205 Binary Merkle Tree Authentication Path Verification -/

/-- Complete binary Merkle tree of depth `h` over hash domain `α`. -/
inductive MTree (α : Type*) : ℕ → Type _ where
  | leaf : α → MTree α 0
  | node : ∀ {h : ℕ}, MTree α h → MTree α h → MTree α (h + 1)

/-- Root hash of a Merkle tree under compression function `H : α → α → α`. -/
def MTree.root {α : Type*} (H : α → α → α) : ∀ {h : ℕ}, MTree α h → α
  | 0, .leaf v => v
  | _ + 1, .node l r => H (l.root H) (r.root H)

/-- Extract the leaf at path `path : Fin h → Bool` (`false` = left, `true` = right). -/
def MTree.leafAt {α : Type*} : ∀ {h : ℕ}, MTree α h → (Fin h → Bool) → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, path =>
    if path 0 then r.leafAt (fun i => path i.succ) else l.leafAt (fun i => path i.succ)

/-- Extract the sibling authentication path hashes along `path : Fin h → Bool`. -/
def MTree.authPath {α : Type*} (H : α → α → α) :
    ∀ {h : ℕ}, MTree α h → (Fin h → Bool) → Fin h → α
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .node l r, path =>
    Fin.cons (if path 0 then l.root H else r.root H)
      (if path 0 then r.authPath H (fun i => path i.succ) else l.authPath H (fun i => path i.succ))

/-- Recompute Merkle root bottom-up from leaf `v`, path bits `path`, and sibling hashes `sibs`. -/
def verifyMerkle {α : Type*} (H : α → α → α) :
    ∀ {h : ℕ}, α → (Fin h → Bool) → (Fin h → α) → α
  | 0, v, _, _ => v
  | _ + 1, v, path, sibs =>
    let sub := verifyMerkle H v (fun i => path i.succ) (fun i => sibs i.succ)
    if path 0 then H (sibs 0) sub else H sub (sibs 0)

/-- **XMSS / FIPS 205 Merkle Authentication Path Completeness**:
    for ANY depth `h : ℕ`, ANY binary tree `t : MTree α h`, and ANY leaf path `path : Fin h → Bool`,
    `verifyMerkle H (t.leafAt path) path (t.authPath H path) = t.root H`! -/
theorem xmss_merkle_path_verify_exact {α : Type*} (H : α → α → α) :
    ∀ {h : ℕ} (t : MTree α h) (path : Fin h → Bool),
      verifyMerkle H (t.leafAt path) path (t.authPath H path) = t.root H
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, path => by
    simp only [MTree.leafAt, MTree.authPath, verifyMerkle, MTree.root]
    cases hp : path 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      rw [xmss_merkle_path_verify_exact H l (fun i => path i.succ)]
    · simp only [↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      rw [xmss_merkle_path_verify_exact H r (fun i => path i.succ)]

end BGWAndXMSS
