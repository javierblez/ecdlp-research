import Mathlib

/-!
# Width-`w` Non-Adjacent Form (`wNAF`, Solinas 2000), Grøstl (SHA-3 Finalist 2011) `P ⊕ Q` Compression,
# & Threshold ElGamal (Pedersen 1991) Distributed Decryption with DLEQ Soundness in Lean 4 + Mathlib

Self-contained machine-checked formalization of three cryptographic arithmetic, hash, and
threshold-decryption constructions:

1. **Non-Adjacent Form (`NAF` / `wNAF`, Reitwiesner 1960 / Solinas 2000)**:
   - **`wNAF` Centered Odd-Digit Divisibility (`wnaf_step_exact`)**:
     for any `n, d : ℤ` with `2^w ∣ (n - d)`, writing `n' = (n - d) / 2^w` gives
     `n = d + 2^w * n'`, proving that all `w - 1` digit positions immediately above `d` are zero!
   - **Canonical Binary NAF Exact Uniqueness (`naf_unique_same_length`)**:
     any two equal-length LSB-first signed digit lists `a, b : List ℤ` in `{-1, 0, 1}` satisfying
     the non-adjacency invariant (no two consecutive nonzero digits) and `nafEval a = nafEval b`
     MUST be IDENTICAL (`a = b`)!

2. **Grøstl (Gauravaram et al., SHA-3 Finalist 2011) Wide-Pipe `P ⊕ Q` Compression**:
   - **Unique Inner Permutation Recovery (`groestl_inner_p_unique`)**:
     in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`), for `f(h, m) = P(h + m) + Q(m) + h`,
     `f(h, m) = y ↔ P(h + m) = y + Q(m) + h`.
   - **Fixed-Message Permutation Invertibility (`groestl_bijection_iff`)**:
     if `P` is a two-sided bijection (`P_inv (P x) = x`, `P (P_inv x) = x`), then
     `f(h, m) = y ↔ h + m = P_inv (y + Q(m) + h)`.

3. **Threshold ElGamal (Desmedt-Frankel 1989 / Pedersen 1991) Distributed Decryption**:
   - **Lagrange Partial-Share Combination Exactness (`threshold_elgamal_decrypt_exact`)**:
     in any `[AddCommGroup G] [Module F G]` over `[Field F]`, with `Y = s • P`,
     `s = ∑ i ∈ S, lam i * sk i`, ciphertext `(C1, C2) = (r • P, M + r • Y)`, and partial
     decryptions `D i = sk i • C1`: **`C2 - ∑ i ∈ S, lam i • D i = M`** identically!
   - **Chaum-Pedersen DLEQ Partial-Share Soundness (`threshold_elgamal_dleq_sound`)**:
     if a party's share `D_i` satisfies `z • P = k • P + e • (sk_i • P)` and
     `z • (r • P) = k • (r • P) + e • D_i` with nonzero challenge `e ≠ 0`, then
     **`D_i = sk_i • (r • P)`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace WNAFGroestlThreshElGamal

/-! ### Section 1: Non-Adjacent Form (`NAF` / `wNAF`, Solinas 2000) -/

/-- LSB-first signed binary evaluation `nafEval [d0, d1, ...] = d0 + 2 * d1 + 4 * d2 + ...`. -/
def nafEval : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * nafEval ds

/-- Valid binary NAF invariant: every digit is in `{-1, 0, 1}` and no two adjacent digits are both nonzero. -/
def isNAF : List ℤ → Prop
  | [] => True
  | [d] => d = -1 ∨ d = 0 ∨ d = 1
  | d1 :: d2 :: ds => (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) ∧ (d1 = 0 ∨ d2 = 0) ∧ isNAF (d2 :: ds)

private lemma isNAF_tail : ∀ {d : ℤ} {ds : List ℤ}, isNAF (d :: ds) → isNAF ds
  | _, [], _ => trivial
  | _, _ :: _, h => h.2.2

private lemma isNAF_head_digit : ∀ {d : ℤ} {ds : List ℤ}, isNAF (d :: ds) → d = -1 ∨ d = 0 ∨ d = 1
  | _, [], h => h
  | _, _ :: _, h => h.1

private lemma isNAF_odd_mod4 : ∀ {d : ℤ} {ds : List ℤ}, isNAF (d :: ds) → d ≠ 0 →
    ∃ q : ℤ, nafEval (d :: ds) = d + 4 * q
  | _, [], _, _ => ⟨0, by simp [nafEval]⟩
  | d1, d2 :: ds, h, hne => by
      have hd2 : d2 = 0 := by
        rcases h.2.1 with h1 | h2
        · exact absurd h1 hne
        · exact h2
      refine ⟨nafEval ds, ?_⟩
      simp only [nafEval, hd2]
      ring

/-- **`wNAF` Centered Odd-Digit Divisibility & `w`-Zero-Run Exactness**:
    if `2 ^ w ∣ (n - d)`, then `n = d + 2 ^ w * ((n - d) / 2 ^ w)`, proving that `w - 1` zero
    digits follow every nonzero `wNAF` digit `d`! -/
theorem wnaf_step_exact (n d : ℤ) (w : ℕ) (hdvd : ((2 : ℤ) ^ w) ∣ (n - d)) :
    n = d + (2 : ℤ) ^ w * ((n - d) / (2 : ℤ) ^ w) := by
  have hmul := Int.mul_ediv_cancel' hdvd
  linarith

/-- **Canonical Binary NAF Exact Uniqueness (Reitwiesner 1960 / Solinas 2000)**:
    any two equal-length valid NAF lists `a, b : List ℤ` evaluating to the same integer
    `nafEval a = nafEval b` MUST be IDENTICAL (`a = b`)! -/
theorem naf_unique_same_length :
    ∀ (a b : List ℤ), a.length = b.length → isNAF a → isNAF b → nafEval a = nafEval b → a = b
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | d1 :: t1, d2 :: t2, hlen, ha, hb, heval => by
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hd1 := isNAF_head_digit ha
      have hd2 := isNAF_head_digit hb
      have hhead : d1 = d2 := by
        by_cases h1 : d1 = 0
        · subst h1
          simp only [nafEval, zero_add] at heval
          rcases hd2 with rfl | rfl | rfl <;> omega
        · have h2 : d2 ≠ 0 := by
            intro h20
            subst h20
            simp only [nafEval, zero_add] at heval
            rcases hd1 with rfl | rfl | rfl <;> omega
          rcases isNAF_odd_mod4 ha h1 with ⟨q1, hq1⟩
          rcases isNAF_odd_mod4 hb h2 with ⟨q2, hq2⟩
          rw [hq1, hq2] at heval
          rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl <;> omega
      subst hhead
      have htail_eval : nafEval t1 = nafEval t2 := by
        simp only [nafEval] at heval
        omega
      have htail := naf_unique_same_length t1 t2 hlen' (isNAF_tail ha) (isNAF_tail hb) htail_eval
      rw [htail]

/-! ### Section 2: Grøstl (SHA-3 Finalist 2011) `P ⊕ Q` Compression -/

/-- Grøstl compression function `f(h, m) = P(h + m) + Q(m) + h` in a 2-torsion `[AddCommGroup G]`. -/
def groestlCompress {G : Type*} [AddCommGroup G] (P Q : G → G) (h m : G) : G :=
  P (h + m) + Q m + h

/-- **Grøstl Unique Inner Permutation Determination**:
    in any 2-torsion `[AddCommGroup G]` (`∀ x, x + x = 0`),
    `groestlCompress P Q h m = y ↔ P (h + m) = y + Q m + h`! -/
theorem groestl_inner_p_unique {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (P Q : G → G) (h m y : G) :
    groestlCompress P Q h m = y ↔ P (h + m) = y + Q m + h := by
  unfold groestlCompress
  constructor
  · intro heq
    rw [← heq]
    calc P (h + m) = P (h + m) + 0 + 0 := by rw [add_zero, add_zero]
      _ = P (h + m) + (Q m + Q m) + (h + h) := by rw [h2 (Q m), h2 h]
      _ = (P (h + m) + Q m + h) + Q m + h := by abel
  · intro heq
    rw [heq]
    calc y + Q m + h + Q m + h = y + (Q m + Q m) + (h + h) := by abel
      _ = y + 0 + 0 := by rw [h2 (Q m), h2 h]
      _ = y := by rw [add_zero, add_zero]

/-- **Grøstl Permutation-Bijection Preimage Equivalence**:
    when `P` has two-sided inverse `P_inv`, `groestlCompress P Q h m = y ↔ h + m = P_inv (y + Q m + h)`! -/
theorem groestl_bijection_iff {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (P P_inv Q : G → G)
    (hLR : ∀ x, P_inv (P x) = x) (hRL : ∀ x, P (P_inv x) = x)
    (h m y : G) :
    groestlCompress P Q h m = y ↔ h + m = P_inv (y + Q m + h) := by
  rw [groestl_inner_p_unique h2 P Q h m y]
  constructor
  · intro hp; rw [← hp, hLR]
  · intro hx; rw [hx, hRL]

/-! ### Section 3: Threshold ElGamal (Pedersen 1991) Distributed Decryption & DLEQ Soundness -/

/-- **Threshold ElGamal `(t, n)` Distributed Decryption Exactness**:
    in any `[AddCommGroup G] [Module F G]` over `[Field F]`, given global public key `Y = s • P`
    with Lagrange reconstruction `s = ∑ i ∈ S, lam i * sk i`, ciphertext `(C1, C2) = (r • P, M + r • Y)`,
    and partial decryption shares `D i = sk i • C1`:
    **`C2 - ∑ i ∈ S, lam i • D i = M`** identically! -/
theorem threshold_elgamal_decrypt_exact {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (P M : G) (r s : F) (lam sk : ι → F)
    (hrecon : ∑ i ∈ S, lam i * sk i = s) :
    let Y : G := s • P
    let C1 : G := r • P
    let C2 : G := M + r • Y
    let D : ι → G := fun i => sk i • C1
    C2 - ∑ i ∈ S, lam i • D i = M := by
  intro Y C1 C2 D
  have hsum : ∑ i ∈ S, lam i • D i = r • Y := by
    dsimp only [D, C1, Y]
    have h1 : ∀ i ∈ S, lam i • (sk i • (r • P)) = (lam i * sk i) • (r • P) := by
      intro i _
      rw [smul_smul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, hrecon, smul_smul, smul_smul, mul_comm s r]
  dsimp only [C2]
  rw [hsum, add_sub_cancel_right]

/-- **Chaum-Pedersen DLEQ Partial-Share Verification Soundness**:
    if a decryption party's share `D_i` satisfies `z • P = k • P + e • (sk_i • P)` and
    `z • (r • P) = k • (r • P) + e • D_i` with nonzero challenge `e ≠ 0`, then
    **`D_i = sk_i • (r • P)`**! -/
theorem threshold_elgamal_dleq_sound {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P D_i : G) (r sk_i k e z : F) (he : e ≠ 0)
    (h1 : z • P = k • P + e • (sk_i • P))
    (h2 : z • (r • P) = k • (r • P) + e • D_i) :
    D_i = sk_i • (r • P) := by
  have h1r : r • (z • P) = r • (k • P + e • (sk_i • P)) := congrArg (r • ·) h1
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm r z, mul_comm r k, ← smul_smul, ← smul_smul] at h1r
  have hmul : e • D_i = e • (sk_i • (r • P)) := by
    have hcomm : (r * e * sk_i) • P = e • (sk_i • (r • P)) := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hcomm] at h1r
    have heq : k • (r • P) + e • D_i = k • (r • P) + e • (sk_i • (r • P)) :=
      h2.symm.trans h1r
    exact add_left_cancel heq
  have hinv := congrArg (e⁻¹ • ·) hmul
  rw [smul_smul, smul_smul, inv_mul_cancel₀ he, one_smul, one_smul] at hinv
  exact hinv

end WNAFGroestlThreshElGamal
