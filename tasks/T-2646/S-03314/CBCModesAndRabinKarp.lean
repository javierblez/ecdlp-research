import Mathlib

/-!
# CBC / CTR Block-Cipher Modes, Raw CBC-MAC Concatenation Forgery (Bellare-Kilian-Rogaway 1994),
# and Rabin-Karp (1987) Rolling Polynomial Hash in Lean 4 + Mathlib

Self-contained machine-checked formalization of classical symmetric modes of operation and
rolling polynomial string hashing:

1. **CBC & CTR Block-Cipher Modes of Operation (NIST SP 800-38A)** over ANY characteristic-2
   block ring `R` (`∀ x : R, x + x = 0`) and block cipher `(E, D)` (`∀ x, D (E x) = x`):
   - **Multi-Block CBC Exact Decryption (`cbc_mode_exact_decrypt`)**: for EVERY plaintext block
     list `Ps : List R` and EVERY initialization vector `iv : R`, `cbcDec D iv (cbcEnc E iv Ps) = Ps`.
   - **Multi-Block CTR Exact Involution (`ctr_mode_exact_decrypt`)**: for EVERY message `Ps : List R`,
     nonce/counter start `ctr : ℕ`, and keystream function `F : ℕ → R` (no invertibility needed!),
     `ctrCrypt F ctr (ctrCrypt F ctr Ps) = Ps`.

2. **Raw Variable-Length CBC-MAC Concatenation Forgery (Bellare-Kilian-Rogaway 1994)**:
   - **Exact CBC-MAC Append Recurrence (`cbcMac_append`)**:
     `cbcMac E iv (M1 ++ M2) = cbcMac E (cbcMac E iv M1) M2`.
   - **Textbook Universal Concatenation Forgery (`cbc_mac_concatenation_forgery`)**:
     given valid raw CBC-MAC tags `T1 = cbcMac E 0 M1` and `T2 = cbcMac E 0 (b :: rest)` for
     ANY two messages `M1` and `b :: rest`, the forged message `M1 ++ ((b + T1) :: rest)` has
     EXACT tag **`cbcMac E 0 (M1 ++ ((b + T1) :: rest)) = T2`** WITHOUT knowing the cipher `E`!

3. **Rabin-Karp (1987) Rolling Polynomial Hash**:
   - **Exact O(1) Sliding-Window Update Identity (`rabin_karp_rolling_exact`)**: over ANY
     commutative ring `R`, sliding a length-`w` window `[s_0, ..., s_{w-1}]` to
     `[s_1, ..., s_w]` with radix `B` satisfies
     `rkHash B (fun i => s (i + 1)) w = (rkHash B s w - s 0 * B^(w - 1)) * B + s w`!
   - **Exact Rabin-Karp Modular Prime Collision Bound (`rabin_karp_eval_collision_bound`)**:
     over any finite field `F`, two distinct length-`w` strings collide on at most `w - 1`
     bases `B ∈ F`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace CBCModesRabinKarp

open Polynomial

/-! ### Section 1: CBC & CTR Block-Cipher Modes -/

/-- CBC-mode encryption of block list `Ps` starting from `iv` under block cipher `E`. -/
def cbcEnc {R : Type*} [Add R] (E : R → R) : R → List R → List R
  | _, [] => []
  | prev, p :: ps =>
    let c := E (prev + p)
    c :: cbcEnc E c ps

/-- CBC-mode decryption of ciphertext list `Cs` starting from `iv` under inverse cipher `D`. -/
def cbcDec {R : Type*} [Add R] (D : R → R) : R → List R → List R
  | _, [] => []
  | prev, c :: cs =>
    let p := prev + D c
    p :: cbcDec D c cs

/-- **CBC-Mode Multi-Block Exact Decryption**:
    for ANY characteristic-2 block ring `R` (`∀ x, x + x = 0`), block cipher `(E, D)` with
    `∀ x, D (E x) = x`, arbitrary IV `iv`, and arbitrary message `Ps : List R`,
    `cbcDec D iv (cbcEnc E iv Ps) = Ps`. -/
theorem cbc_mode_exact_decrypt {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (E D : R → R) (hDE : ∀ x, D (E x) = x) :
    ∀ (Ps : List R) (iv : R), cbcDec D iv (cbcEnc E iv Ps) = Ps
  | [], _ => rfl
  | p :: ps, iv => by
    simp only [cbcEnc, cbcDec, hDE]
    have hrec : iv + (iv + p) = p := by
      calc iv + (iv + p) = (iv + iv) + p := by ring
        _ = p := by rw [hchar2 iv, zero_add]
    rw [hrec, cbc_mode_exact_decrypt hchar2 E D hDE ps (E (iv + p))]

/-- CTR-mode stream encryption/decryption starting at counter `ctr` using PRF `F : ℕ → R`. -/
def ctrCrypt {R : Type*} [Add R] (F : ℕ → R) : ℕ → List R → List R
  | _, [] => []
  | ctr, x :: xs => (x + F ctr) :: ctrCrypt F (ctr + 1) xs

/-- **CTR-Mode Multi-Block Exact Involution**:
    for ANY PRF `F : ℕ → R` (no invertibility required!) over any characteristic-2 ring `R`,
    `ctrCrypt F ctr (ctrCrypt F ctr Ps) = Ps`. -/
theorem ctr_mode_exact_decrypt {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (F : ℕ → R) :
    ∀ (Ps : List R) (ctr : ℕ), ctrCrypt F ctr (ctrCrypt F ctr Ps) = Ps
  | [], _ => rfl
  | x :: xs, ctr => by
    simp only [ctrCrypt]
    have hrec : x + F ctr + F ctr = x := by
      calc x + F ctr + F ctr = x + (F ctr + F ctr) := by ring
        _ = x := by rw [hchar2 (F ctr), add_zero]
    rw [hrec, ctr_mode_exact_decrypt hchar2 F xs (ctr + 1)]

/-! ### Section 2: Raw CBC-MAC Concatenation Forgery (Bellare-Kilian-Rogaway 1994) -/

/-- Raw CBC-MAC chaining state starting from `iv` under block cipher `E`. -/
def cbcMac {R : Type*} [Add R] (E : R → R) : R → List R → R
  | st, [] => st
  | st, b :: bs => cbcMac E (E (st + b)) bs

/-- **CBC-MAC Append Recurrence**: `cbcMac E iv (M1 ++ M2) = cbcMac E (cbcMac E iv M1) M2`. -/
theorem cbcMac_append {R : Type*} [Add R] (E : R → R) :
    ∀ (M1 M2 : List R) (iv : R), cbcMac E iv (M1 ++ M2) = cbcMac E (cbcMac E iv M1) M2
  | [], _, _ => rfl
  | b :: bs, M2, iv => by
    simp only [List.cons_append, cbcMac]
    exact cbcMac_append E bs M2 (E (iv + b))

/-- **Bellare-Kilian-Rogaway (1994) Raw CBC-MAC Variable-Length Forgery Theorem**:
    over ANY characteristic-2 block ring `R` and ANY block cipher `E : R → R`, given valid tags
    `T1 = cbcMac E 0 M1` and `T2 = cbcMac E 0 (b :: rest)`, the concatenated message
    `M_forge = M1 ++ ((b + T1) :: rest)` ALWAYS produces the EXACT valid tag `T2`! -/
theorem cbc_mac_concatenation_forgery {R : Type*} [CommRing R]
    (hchar2 : ∀ x : R, x + x = 0) (E : R → R)
    (M1 rest : List R) (b : R) :
    let T1 : R := cbcMac E 0 M1
    let T2 : R := cbcMac E 0 (b :: rest)
    cbcMac E 0 (M1 ++ ((b + T1) :: rest)) = T2 := by
  intro T1 T2
  rw [cbcMac_append]
  dsimp only [T1, T2]
  simp only [cbcMac, zero_add]
  have hcancel : cbcMac E 0 M1 + (b + cbcMac E 0 M1) = b := by
    calc cbcMac E 0 M1 + (b + cbcMac E 0 M1)
        = (cbcMac E 0 M1 + cbcMac E 0 M1) + b := by ring
      _ = b := by rw [hchar2, zero_add]
  rw [hcancel]

/-! ### Section 3: Rabin-Karp (1987) Rolling Polynomial Hash -/

/-- Big-endian Rabin-Karp polynomial hash of length-`w` window `s 0, ..., s (w - 1)` at base `B`:
    `rkHash B s w = ∑ i ∈ range w, s i * B ^ (w - 1 - i)`. -/
def rkHash {R : Type*} [CommRing R] (B : R) (s : ℕ → R) (w : ℕ) : R :=
  ∑ i ∈ Finset.range w, s i * B ^ (w - 1 - i)

/-- **Rabin-Karp O(1) Exact Sliding-Window Recurrence**:
    for any window length `w ≥ 1`, radix `B : R`, and character stream `s : ℕ → R` over ANY
    commutative ring `R`,
    `rkHash B (fun i => s (i + 1)) w = (rkHash B s w - s 0 * B^(w - 1)) * B + s w`! -/
theorem rabin_karp_rolling_exact {R : Type*} [CommRing R] (B : R) (s : ℕ → R)
    (w : ℕ) (hw : 1 ≤ w) :
    rkHash B (fun i => s (i + 1)) w = (rkHash B s w - s 0 * B ^ (w - 1)) * B + s w := by
  unfold rkHash
  cases w with
  | zero => omega
  | succ m =>
    have hL : (∑ i ∈ Finset.range (m + 1), s (i + 1) * B ^ (m - i)) =
        (∑ i ∈ Finset.range m, s (i + 1) * B ^ (m - i)) + s (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hR : (∑ i ∈ Finset.range (m + 1), s i * B ^ (m - i)) =
        (∑ i ∈ Finset.range m, s (i + 1) * B ^ (m - (i + 1))) + s 0 * B ^ m := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
    simp only [Nat.add_sub_cancel]
    rw [hL, hR, add_sub_cancel_right, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have hexp : m - i = (m - (i + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma coeff_sum_eq {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma eval_sum_eq {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma natDegree_sum_le_bound {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial F) (D : ℕ)
    (hD : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (natDegree_add_le _ _)
      (max_le (hD a (Finset.mem_insert_self a t))
              (ih fun i hi => hD i (Finset.mem_insert_of_mem hi)))

/-- **Rabin-Karp Exact Polynomial-Hash Collision Bound (`#colliding bases ≤ w - 1`)**:
    over ANY finite field `F`, two distinct length-`w` strings `s1, s2` (`∃ k < w, s1 k ≠ s2 k`)
    can have equal Rabin-Karp hash `rkHash B s1 w = rkHash B s2 w` for AT MOST `w - 1` bases
    `B ∈ F`! -/
theorem rabin_karp_collision_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s1 s2 : ℕ → F) (w k : ℕ) (hk : k < w) (hdiff : s1 k ≠ s2 k) :
    (Finset.univ.filter (fun B : F => rkHash B s1 w = rkHash B s2 w)).card ≤ w - 1 := by
  let P : Polynomial F := ∑ i ∈ Finset.range w, C (s1 i - s2 i) * X ^ (w - 1 - i)
  have hP_eval : ∀ B : F, P.eval B = rkHash B s1 w - rkHash B s2 w := by
    intro B
    dsimp only [P]
    unfold rkHash
    rw [eval_sum_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      ring
  have hP_ne : P ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun q : Polynomial F => q.coeff (w - 1 - k)) hzero
    dsimp only [P] at hcoeff
    rw [coeff_sum_eq, coeff_zero, Finset.sum_eq_single k] at hcoeff
    · rw [coeff_C_mul, coeff_X_pow] at hcoeff
      simp only [↓reduceIte, mul_one] at hcoeff
      exact hdiff (sub_eq_zero.mp hcoeff)
    · intro i hi hne
      rw [coeff_C_mul, coeff_X_pow]
      have hiw : i < w := Finset.mem_range.mp hi
      have hneq : w - 1 - k ≠ w - 1 - i := by omega
      simp only [hneq, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hP_deg : P.natDegree ≤ w - 1 := by
    dsimp only [P]
    refine natDegree_sum_le_bound (Finset.range w) _ (w - 1) fun i hi => ?_
    have hiw : i < w := Finset.mem_range.mp hi
    calc (C (s1 i - s2 i) * X ^ (w - 1 - i)).natDegree
        ≤ (C (s1 i - s2 i)).natDegree + (X ^ (w - 1 - i)).natDegree := natDegree_mul_le
      _ ≤ 0 + (w - 1 - i) := add_le_add (by simp) (natDegree_X_pow_le _)
      _ ≤ w - 1 := by omega
  have hsub : Finset.univ.filter (fun B : F => rkHash B s1 w = rkHash B s2 w) ⊆ P.roots.toFinset := by
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def, hP_eval B, hB, sub_self]
  calc (Finset.univ.filter (fun B : F => rkHash B s1 w = rkHash B s2 w)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := card_roots' P
    _ ≤ w - 1 := hP_deg

end CBCModesRabinKarp
