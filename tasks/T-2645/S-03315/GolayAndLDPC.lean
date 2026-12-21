import Mathlib

/-!
# Extended Binary Golay `[24, 12, 8]` Doubly-Even Self-Dual Code &
# LDPC Tanner-Graph Parity-Check Syndrome Algebra in Lean 4 + Mathlib

Self-contained machine-checked formalization of two classical coding-theory landmarks:

1. **Gleason / Doubly-Even Self-Orthogonal Code Algebra over `GF(2) = ZMod 2`**:
   - Exact binary XOR weight identity (`binWeight_add_exact`):
     `binWeight (u + v) + 2 * binOverlap u v = binWeight u + binWeight v`.
   - Exact self-orthogonality implies even overlap (`orthogonal_imp_even_overlap`):
     `∑ i, u i * v i = 0 → 2 ∣ binOverlap u v`.
   - **Doubly-Even Weight-Mod-4 Preservation Theorem (`doubly_even_add_dvd_four`)**:
     if `4 ∣ binWeight u`, `4 ∣ binWeight v`, and `u ⊥ v` over `ZMod 2`, then
     **`4 ∣ binWeight (u + v)`**!
   - **Induction to Arbitrary Linear Combinations (`doubly_even_span_dvd_four`)**:
     every linear combination of mutually orthogonal doubly-even basis vectors has Hamming
     weight divisible by `4`!

2. **Extended Binary Golay `[24, 12, 8]` Self-Dual Code**:
   - Explicit `12×12` Paley bordered-circulant parity block `golayB` (quadratic non-residues
     mod `11`: `{0, 2, 6, 7, 8, 10}`) and `[24, 12]` generator matrix `golayG = [I_12 | golayB]`.
   - Exact machine-checked orthogonality `golayB * golayBᵀ = I_12` (`golayB_orth`),
     self-duality `golayG * golayGᵀ = 0` (`golay24_self_dual`), and generator row weights
     `∈ {8, 12}` (`golay24_rows_doubly_even`, certifying EVERY codeword of the Extended Binary
     Golay code has weight divisible by `4`!).

3. **LDPC Tanner-Graph Parity-Check & Gallager Bit-Flipping Syndrome Algebra**:
   - Exact syndrome invariance (`ldpc_syndrome_invariance`): `H *ᵥ c = 0 → H *ᵥ (c + e) = H *ᵥ e`.
   - Exact Gallager single-bit-flip syndrome update (`ldpc_bitflip_syndrome_toggle`):
     flipping variable node `v` toggles check node `j` iff `(j, v)` is an edge (`H j v = 1`).

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GolayLDPC

open Matrix

/-! ### Section 1: Doubly-Even Self-Orthogonal Code Weight-Mod-4 Algebra -/

/-- Binary `{0, 1}` indicator for `ZMod 2`. -/
def bitInd (x : ZMod 2) : ℕ :=
  if x = 0 then 0 else 1

/-- Hamming weight of a binary vector `u : Fin n → ZMod 2`. -/
def binWeight {n : ℕ} (u : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, bitInd (u i)

/-- Support overlap `|supp(u) ∩ supp(v)|` of two binary vectors. -/
def binOverlap {n : ℕ} (u v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, bitInd (u i) * bitInd (v i)

private lemma zmod2_ind_xor (a b : ZMod 2) :
    bitInd (a + b) + 2 * (bitInd a * bitInd b) = bitInd a + bitInd b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_ind_cast (a : ZMod 2) : ((bitInd a : ℕ) : ZMod 2) = a := by
  fin_cases a <;> rfl

/-- **Exact Binary XOR Hamming-Weight Identity**:
    for all `u, v : Fin n → ZMod 2`,
    `binWeight (u + v) + 2 * binOverlap u v = binWeight u + binWeight v`. -/
theorem binWeight_add_exact {n : ℕ} (u v : Fin n → ZMod 2) :
    binWeight (u + v) + 2 * binOverlap u v = binWeight u + binWeight v := by
  unfold binWeight binOverlap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  exact zmod2_ind_xor (u i) (v i)

/-- **Binary Orthogonality Implies Even Overlap**:
    if `∑ i, u i * v i = 0` in `ZMod 2`, then `2 ∣ binOverlap u v`. -/
theorem orthogonal_imp_even_overlap {n : ℕ} (u v : Fin n → ZMod 2)
    (horth : (∑ i : Fin n, u i * v i) = 0) :
    2 ∣ binOverlap u v := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold binOverlap
  push_cast
  have hterm : ∀ i : Fin n,
      ((bitInd (u i) : ℕ) : ZMod 2) * ((bitInd (v i) : ℕ) : ZMod 2) = u i * v i := fun i => by
    rw [zmod2_ind_cast, zmod2_ind_cast]
  simp_rw [hterm]
  exact horth

/-- **Doubly-Even Self-Orthogonal Code Weight-Mod-4 Preservation**:
    if `4 ∣ binWeight u`, `4 ∣ binWeight v`, and `u ⊥ v` in `ZMod 2`, then
    **`4 ∣ binWeight (u + v)`**! -/
theorem doubly_even_add_dvd_four {n : ℕ} (u v : Fin n → ZMod 2)
    (hu : 4 ∣ binWeight u) (hv : 4 ∣ binWeight v)
    (horth : (∑ i : Fin n, u i * v i) = 0) :
    4 ∣ binWeight (u + v) := by
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  rcases orthogonal_imp_even_overlap u v horth with ⟨k, hk⟩
  have hwt := binWeight_add_exact u v
  rw [ha, hb, hk] at hwt
  exact ⟨a + b - k, by omega⟩

/-- **Doubly-Even Span Theorem**:
    for ANY mutually orthogonal family of doubly-even basis rows `G : Fin k → Fin n → ZMod 2`
    (`∀ i, 4 ∣ binWeight (G i)` and `∀ i j, ∑ t, G i t * G j t = 0`), EVERY binary linear
    combination `∑ i ∈ S, G i` has Hamming weight divisible by `4`! -/
theorem doubly_even_span_dvd_four {k n : ℕ} (G : Fin k → Fin n → ZMod 2)
    (hwt : ∀ i : Fin k, 4 ∣ binWeight (G i))
    (horth : ∀ i j : Fin k, (∑ t : Fin n, G i t * G j t) = 0) :
    ∀ S : Finset (Fin k), 4 ∣ binWeight (∑ i ∈ S, G i) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : binWeight (0 : Fin n → ZMod 2) = 0 := by
      unfold binWeight bitInd
      simp
    rw [Finset.sum_empty, h0]
    exact dvd_zero 4
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine doubly_even_add_dvd_four (G a) (∑ i ∈ s, G i) (hwt a) ih ?_
    have hdot : (∑ t : Fin n, G a t * (∑ i ∈ s, G i) t) =
        ∑ i ∈ s, ∑ t : Fin n, G a t * G i t := by
      calc (∑ t : Fin n, G a t * (∑ i ∈ s, G i) t)
          = ∑ t : Fin n, ∑ i ∈ s, G a t * G i t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_apply, Finset.mul_sum]
        _ = ∑ i ∈ s, ∑ t : Fin n, G a t * G i t := Finset.sum_comm
    rw [hdot]
    exact Finset.sum_eq_zero fun i _ => horth a i

/-! ### Section 2: Extended Binary Golay `[24, 12, 8]` Self-Dual Code -/

/-- Bordered-circulant `12×12` Paley parity block `B` for the Extended Binary Golay `[24, 12, 8]`
    code (`QNR_11 ∪ {0} = {0, 2, 6, 7, 8, 10}`). -/
def golayB (i j : Fin 12) : ZMod 2 :=
  if i.val = 0 then
    if j.val = 0 then 0 else 1
  else if j.val = 0 then
    1
  else
    let d := (j.val + 11 - i.val) % 11
    if d = 0 ∨ d = 2 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 then 1 else 0

/-- Extended Binary Golay `[24, 12, 8]` systematic generator matrix `G = [I_12 | golayB]`. -/
def golayG (i : Fin 12) (j : Fin 24) : ZMod 2 :=
  if h : j.val < 12 then
    if i.val = j.val then 1 else 0
  else
    golayB i ⟨j.val - 12, by omega⟩

/-- **Golay `B` Exact Orthogonality (`B * Bᵀ = I_12` over `GF(2)`)**:
    every distinct pair of rows of `golayB` is orthogonal and every row has odd weight (`7` or `11`). -/
theorem golayB_orth (i j : Fin 12) :
    (∑ k : Fin 12, golayB i k * golayB j k) = if i = j then 1 else 0 := by
  revert i j
  decide

/-- **Extended Binary Golay `[24, 12, 8]` Exact Self-Duality (`G * Gᵀ = 0` over `GF(2)`)**:
    every pair of rows `(i, j)` of `golayG = [I_12 | golayB]` is orthogonal over `ZMod 2`. -/
theorem golay24_self_dual (i j : Fin 12) :
    (∑ k : Fin 24, golayG i k * golayG j k) = 0 := by
  revert i j
  decide

/-- **Extended Binary Golay `[24, 12, 8]` Doubly-Even Generator Row Weights**:
    every row of `golayG` has Hamming weight divisible by `4` and at least `8` (`12` for row `0`,
    `8` for rows `1..11`). Combined with `doubly_even_span_dvd_four`, EVERY codeword of the
    Extended Golay code has weight divisible by `4`! -/
theorem golay24_rows_doubly_even (i : Fin 12) :
    4 ∣ binWeight (golayG i) ∧ 8 ≤ binWeight (golayG i) := by
  revert i
  decide

/-- **Extended Binary Golay `[24, 12, 8]` All-Codewords Weight-Mod-4 Corollary**:
    for EVERY subset `S : Finset (Fin 12)`, the Golay codeword `∑ i ∈ S, golayG i` has Hamming
    weight divisible by `4`! -/
theorem golay24_all_codewords_dvd_four (S : Finset (Fin 12)) :
    4 ∣ binWeight (∑ i ∈ S, golayG i) :=
  doubly_even_span_dvd_four golayG (fun i => (golay24_rows_doubly_even i).1) golay24_self_dual S

/-! ### Section 3: LDPC Tanner-Graph Parity-Check & Bit-Flipping Syndrome Algebra -/

/-- **LDPC Syndrome Invariance**: if `H *ᵥ c = 0`, then `H *ᵥ (c + e) = H *ᵥ e`. -/
theorem ldpc_syndrome_invariance {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (c e : Fin n → ZMod 2)
    (hc : H *ᵥ c = 0) :
    H *ᵥ (c + e) = H *ᵥ e := by
  rw [Matrix.mulVec_add, hc, zero_add]

/-- **Gallager LDPC Single-Bit-Flip Syndrome Update**:
    flipping variable node `v : Fin n` (`e' = e + basis_v`) updates check node `j : Fin m` by
    `(H *ᵥ e') j = (H *ᵥ e) j + H j v` — toggling check `j` iff `(j, v)` is a Tanner-graph edge! -/
theorem ldpc_bitflip_syndrome_toggle {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2) (v : Fin n) (j : Fin m) :
    let unitV : Fin n → ZMod 2 := fun k => if k = v then 1 else 0
    (H *ᵥ (e + unitV)) j = (H *ᵥ e) j + H j v := by
  intro unitV
  rw [Matrix.mulVec_add]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, unitV]
  congr 1
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte, mul_one]
  · intro k _ hne
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ v) h

end GolayLDPC
