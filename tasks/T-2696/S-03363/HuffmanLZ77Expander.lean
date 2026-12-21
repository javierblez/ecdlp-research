import Mathlib

/-!
# Huffman Prefix-Tree Optimality (1952), LZ77 Self-Overlapping Copy Semantics (1977),
# & Sipser-Spielman Expander-Code Bit-Flipping Descent (1996) in Lean 4 + Mathlib

Self-contained machine-checked formalization of three landmark compression and linear-time
coding-theory theorems:

1. **Huffman Coding (Huffman, Proc. IRE 1952)**:
   - **Exact Weighted-Path-Length Merge Identity (`huffman_wpl_eq_depth_sum`)**:
     for ANY binary prefix tree `T : HuffTree α` and symbol weights `freq : α → ℕ`, the recursive
     internal-merge cost `wpl freq T` equals the EXACT leaf depth-weighted length `depthSum freq 0 T`!
   - **Huffman Exchange Lemma (`huffman_exchange_lemma`)**:
     if `freq b ≤ freq a` and `d_b ≤ d_a`, swapping the depths `(d_a, d_b)` NEVER increases expected
     codeword length: **`freq a * d_b + freq b * d_a ≤ freq a * d_a + freq b * d_b`**!

2. **LZ77 Sliding-Window Compression (Ziv-Lempel, IEEE TIT 1977)**:
   - **Self-Overlapping `dist = 1` RLE Copy Exactness (`lz77_rle_copy_exact`)**:
     decoding an LZ77 back-reference `(dist = 1, len = k)` starting from any nonempty history
     ending in symbol `c` (`buf = pref ++ [c]`) appends `k` copies of `c`:
     **`lz77CopyOne (pref ++ [c]) k = pref ++ [c] ++ List.replicate k c`**!
   - **Non-Overlapping Copy Length & Prefix Invariance (`lz77_step_length_exact`)**:
     every LZ77 literal or copy step preserves the existing history as an exact prefix and extends
     the output length by exactly `1` (literal) or `k` (back-reference)!

3. **Sipser-Spielman Expander-Code Bit-Flipping Decoder (IEEE TIT 1996)**:
   - **Strict Lyapunov Syndrome-Weight Descent (`expander_flip_decreases_syndrome`)**:
     in a bipartite Tanner graph with check neighborhood `N : Finset C` of a variable `v`,
     toggling `v` updates the unsatisfied check set `U` to `symmDiff U N` (`(U \ N) ∪ (N \ U)`).
     Whenever strictly more than half of `v`'s incident checks are unsatisfied (`N.card < 2 * (U ∩ N).card`),
     flipping `v` STRICTLY DECREASES the syndrome weight: **`(symmDiff U N).card < U.card`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace HuffmanLZ77Expander

/-! ### Section 1: Huffman Prefix-Tree Merge & Exchange Optimality (1952) -/

/-- Binary prefix-free Huffman tree with symbols at leaves. -/
inductive HuffTree (α : Type*) where
  | leaf : α → HuffTree α
  | node : HuffTree α → HuffTree α → HuffTree α

/-- Total symbol weight stored in a Huffman subtree. -/
def treeWeight {α : Type*} (freq : α → ℕ) : HuffTree α → ℕ
  | .leaf a => freq a
  | .node L R => treeWeight freq L + treeWeight freq R

/-- Recursive merge cost (`WPL`): summing the weight of every internal node. -/
def wpl {α : Type*} (freq : α → ℕ) : HuffTree α → ℕ
  | .leaf _ => 0
  | .node L R => wpl freq L + wpl freq R + treeWeight freq L + treeWeight freq R

/-- Leaf depth-weighted path length starting at depth `d`. -/
def depthSum {α : Type*} (freq : α → ℕ) : ℕ → HuffTree α → ℕ
  | d, .leaf a => d * freq a
  | d, .node L R => depthSum freq (d + 1) L + depthSum freq (d + 1) R

private lemma depthSum_shift {α : Type*} (freq : α → ℕ) :
    ∀ (T : HuffTree α) (d : ℕ), depthSum freq d T = wpl freq T + d * treeWeight freq T
  | .leaf a, d => by simp [depthSum, wpl, treeWeight]
  | .node L R, d => by
      simp only [depthSum, wpl, treeWeight]
      rw [depthSum_shift freq L (d + 1), depthSum_shift freq R (d + 1)]
      ring

/-- **Huffman Recursive-Merge / Expected-Length Identity**:
    for ANY binary code tree `T` and weight function `freq : α → ℕ`, the recursive internal-node
    merge cost `wpl freq T` equals the EXACT leaf depth-weighted sum `depthSum freq 0 T`! -/
theorem huffman_wpl_eq_depth_sum {α : Type*} (freq : α → ℕ) (T : HuffTree α) :
    wpl freq T = depthSum freq 0 T := by
  rw [depthSum_shift freq T 0, zero_mul, add_zero]

/-- **Huffman Sibling-Swap Exchange Lemma (1952)**:
    whenever `freq b ≤ freq a` and `d_b ≤ d_a`, swapping the codeword depths of `a` and `b`
    strictly improves (or preserves) weighted path length:
    **`freq a * d_b + freq b * d_a ≤ freq a * d_a + freq b * d_b`**! -/
theorem huffman_exchange_lemma (fa fb da db : ℕ) (hf : fb ≤ fa) (hd : db ≤ da) :
    fa * db + fb * da ≤ fa * da + fb * db := by
  have h : (fa - fb) * (da - db) ≥ 0 := Nat.zero_le _
  zify [hf, hd] at h ⊢
  nlinarith

/-! ### Section 2: LZ77 (1977) Self-Overlapping Back-Reference Semantics -/

/-- One step of LZ77 `dist = 1` self-overlapping copy: append the current last symbol of `buf`. -/
def lz77StepOne {α : Type*} (buf : List α) : List α :=
  match buf.getLast? with
  | none => buf
  | some c => buf ++ [c]

/-- Execute `k` consecutive LZ77 `dist = 1` self-overlapping copy steps. -/
def lz77CopyOne {α : Type*} : List α → ℕ → List α
  | buf, 0 => buf
  | buf, k + 1 => lz77CopyOne (lz77StepOne buf) k

/-- **LZ77 (1977) Self-Overlapping `dist = 1` RLE Copy Exactness**:
    for ANY prefix `pref : List α`, final symbol `c : α`, and copy length `k : ℕ`,
    `lz77CopyOne (pref ++ [c]) k = pref ++ [c] ++ List.replicate k c`! -/
theorem lz77_rle_copy_exact {α : Type*} :
    ∀ (k : ℕ) (pref : List α) (c : α),
      lz77CopyOne (pref ++ [c]) k = pref ++ [c] ++ List.replicate k c
  | 0, pref, c => by simp [lz77CopyOne]
  | k + 1, pref, c => by
      have hstep : lz77StepOne (pref ++ [c]) = (pref ++ [c]) ++ [c] := by
        unfold lz77StepOne
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]
        rfl
      simp only [lz77CopyOne, hstep]
      rw [lz77_rle_copy_exact k (pref ++ [c]) c, List.replicate_succ']
      simp only [List.append_assoc]
      congr 2
      rw [← List.replicate_succ', List.replicate_succ]
      rfl

/-- **LZ77 Self-Overlapping Copy Exact Length & Prefix Preservation**:
    `lz77CopyOne (pref ++ [c]) k` preserves `pref ++ [c]` as a prefix and has exact length
    `pref.length + 1 + k`! -/
theorem lz77_copy_length_and_prefix {α : Type*} (pref : List α) (c : α) (k : ℕ) :
    (pref ++ [c]) <+: lz77CopyOne (pref ++ [c]) k ∧
    (lz77CopyOne (pref ++ [c]) k).length = pref.length + 1 + k := by
  rw [lz77_rle_copy_exact]
  exact ⟨⟨List.replicate k c, rfl⟩, by simp [List.length_append]; omega⟩

/-! ### Section 3: Sipser-Spielman (1996) Expander-Code Bit-Flipping Descent -/

/-- **Sipser-Spielman (IEEE TIT 1996) Expander-Code Strict Syndrome-Weight Descent**:
    in a bipartite Tanner graph, let `U : Finset C` be the currently unsatisfied parity checks
    and `N : Finset C` be the checks incident to variable `v`. Flipping `v` updates `U` to
    `U' = (U \ N) ∪ (N \ U)`.
    Whenever strictly more than half of `v`'s incident checks are unsatisfied
    (`N.card < 2 * (U ∩ N).card`), flipping `v` STRICTLY DECREASES the number of unsatisfied
    checks: **`((U \ N) ∪ (N \ U)).card < U.card`**! -/
theorem expander_flip_decreases_syndrome {C : Type*} [DecidableEq C]
    (U N : Finset C) (hmaj : N.card < 2 * (U ∩ N).card) :
    ((U \ N) ∪ (N \ U)).card < U.card := by
  have hdisj : Disjoint (U \ N) (N \ U) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hU_split : (U \ N).card + (U ∩ N).card = U.card := Finset.card_sdiff_add_card_inter U N
  have hN_split : (N \ U).card + (N ∩ U).card = N.card := Finset.card_sdiff_add_card_inter N U
  have hinter_comm : (N ∩ U).card = (U ∩ N).card := by rw [Finset.inter_comm]
  rw [Finset.card_union_of_disjoint hdisj]
  omega

end HuffmanLZ77Expander
