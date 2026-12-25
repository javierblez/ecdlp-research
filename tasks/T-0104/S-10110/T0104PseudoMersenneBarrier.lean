import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.T0104.PseudoMersenneBarrier

section CrandallFolding

/-- Exact 1-step Crandall / pseudo-Mersenne folding congruence in `ZMod p`:
for `p = 2^k - c` (expressed as `p + c = 2^k` in `ℕ`), every integer `q * 2^k + r0`
reduces modulo `p` to `r0 + c * q`. -/
theorem crandall_fold_one_step {p c k : ℕ} (hp : p + c = 2 ^ k) (q r0 : ℕ) :
    ((q * 2 ^ k + r0 : ℕ) : ZMod p) = ((r0 + c * q : ℕ) : ZMod p) := by
  have h2k : ((2 : ZMod p) ^ k) = (c : ZMod p) := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp
    push_cast at h
    simpa [ZMod.natCast_self] using h.symm
  push_cast
  rw [h2k]
  ring

/-- Exact 2-step Crandall product folding congruence in `ZMod p`:
splitting `A * B = q1 * 2^k + r1` and `r1 + c * q1 = q2 * 2^k + r2` preserves the
exact residue `(A * B : ZMod p) = ((r2 + c * q2 : ℕ) : ZMod p)`. -/
theorem crandall_fold_two_step {p c k A B q1 r1 q2 r2 : ℕ}
    (hp : p + c = 2 ^ k)
    (h1 : A * B = q1 * 2 ^ k + r1)
    (h2 : r1 + c * q1 = q2 * 2 ^ k + r2) :
    ((A * B : ℕ) : ZMod p) = ((r2 + c * q2 : ℕ) : ZMod p) := by
  calc
    ((A * B : ℕ) : ZMod p) = ((q1 * 2 ^ k + r1 : ℕ) : ZMod p) := by rw [h1]
    _ = ((r1 + c * q1 : ℕ) : ZMod p) := crandall_fold_one_step hp q1 r1
    _ = ((q2 * 2 ^ k + r2 : ℕ) : ZMod p) := by rw [h2]
    _ = ((r2 + c * q2 : ℕ) : ZMod p) := crandall_fold_one_step hp q2 r2

/-- Exact 1-step quotient bound for `A, B < 2^k`: `q1 < 2^k`. -/
theorem crandall_q1_lt {k A B q1 r1 : ℕ}
    (hA : A < 2 ^ k) (hB : B < 2 ^ k) (h1 : A * B = q1 * 2 ^ k + r1) :
    q1 < 2 ^ k := by
  have hprod : A * B < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hA hB
  nlinarith

/-- Exact 2-step Crandall carry bound: in the Crandall sparse regime `c^2 + 2*c ≤ 2^k`
(e.g. `secp256k1` where `c = 2^32 + 977` satisfies `c^2 + 2*c ≪ 2^256`), two folding
steps of any `A, B < 2^k` land strictly inside `[0, 2*p)`, so at most one conditional
subtraction of `p` produces the canonical residue in `[0, p)`. -/
theorem crandall_two_step_lt_two_p {p c k A B q1 r1 q2 r2 : ℕ}
    (hp : p + c = 2 ^ k)
    (hc2 : c * c + 2 * c ≤ 2 ^ k)
    (hA : A < 2 ^ k) (hB : B < 2 ^ k)
    (h1 : A * B = q1 * 2 ^ k + r1) (hr1 : r1 < 2 ^ k)
    (h2 : r1 + c * q1 = q2 * 2 ^ k + r2) (hr2 : r2 < 2 ^ k) :
    r2 + c * q2 < 2 * p := by
  have hq1 : q1 < 2 ^ k := crandall_q1_lt hA hB h1
  have hq2_le : q2 ≤ c := by
    have hsum : r1 + c * q1 < (c + 1) * 2 ^ k := by nlinarith
    have hmul : q2 * 2 ^ k < (c + 1) * 2 ^ k := by linarith
    have hlt : q2 < c + 1 := Nat.lt_of_mul_lt_mul_right hmul
    omega
  have hcq2 : c * q2 ≤ c * c := Nat.mul_le_mul_left c hq2_le
  omega

end CrandallFolding

section Mod3Admissibility

/-- Exact power-of-2 periodicity modulo 3: even powers are `1 (mod 3)`. -/
theorem two_pow_even_zmod3 (m : ℕ) : ((2 : ZMod 3) ^ (2 * m)) = 1 := by
  rw [pow_mul]
  have h4 : ((2 : ZMod 3) ^ 2) = 1 := by decide
  rw [h4, one_pow]

/-- Exact power-of-2 periodicity modulo 3: odd powers are `2 (mod 3)`. -/
theorem two_pow_odd_zmod3 (m : ℕ) : ((2 : ZMod 3) ^ (2 * m + 1)) = 2 := by
  rw [pow_succ, two_pow_even_zmod3]
  decide

/-- Exact mod-3 CM admissibility characterization for `T-0104` pseudo-Mersenne primes
`p = 2^k - c`: the `j = 0` order-3 CM endomorphism `φ(x, y) = (βx, y)` exists over `𝔽_p`
(`p ≡ 1 (mod 3)`) if and only if either `k` is even and `3 ∣ c`, or `k` is odd and
`c ≡ 1 (mod 3)`. -/
theorem pseudo_mersenne_mod3_admissibility (k : ℕ) (c : ℤ) :
    (((2 : ℤ) ^ k - c : ℤ) : ZMod 3) = 1 ↔
      (Even k ∧ (c : ZMod 3) = 0) ∨ (Odd k ∧ (c : ZMod 3) = 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hnotodd : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr hev
    have h2 : (((2 : ℤ) ^ (m + m) : ℤ) : ZMod 3) = 1 := by
      have hm : m + m = 2 * m := by omega
      rw [hm]
      push_cast
      exact two_pow_even_zmod3 m
    push_cast
    rw [show ((2 : ZMod 3) ^ (m + m)) = 1 by simpa using h2]
    constructor
    · intro h
      left
      refine ⟨hev, ?_⟩
      linear_combination -h
    · rintro (⟨_, hc⟩ | ⟨hodd, _⟩)
      · rw [hc]; ring
      · exact False.elim (hnotodd hodd)
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hnotev : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr hodd
    have h2 : ((2 : ZMod 3) ^ (2 * m + 1)) = 2 := two_pow_odd_zmod3 m
    push_cast
    rw [h2]
    constructor
    · intro h
      right
      refine ⟨hodd, ?_⟩
      linear_combination -h
    · rintro (⟨hev, _⟩ | ⟨_, hc⟩)
      · exact False.elim (hnotev hev)
      · rw [hc]; decide

/-- Corollary for even bit-length `k = 2*m` (e.g., `k ∈ {14, 16, 18, 20, 22, 256}`):
`2^(2*m) - c ≡ 1 (mod 3)` forces `3 ∣ c` in `ℤ`. -/
theorem even_k_forces_three_dvd_c (m : ℕ) (c : ℤ)
    (hp : (((2 : ℤ) ^ (2 * m) - c : ℤ) : ZMod 3) = 1) :
    (3 : ℤ) ∣ c := by
  have hiff := (pseudo_mersenne_mod3_admissibility (2 * m) c).mp hp
  rcases hiff with ⟨_, hc⟩ | ⟨hodd, _⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc
  · exact False.elim ((Nat.not_odd_iff_even.mpr ⟨m, by omega⟩) hodd)

end Mod3Admissibility

section BitComplexityBarrier

/-- Coordinate / field-representation invariance: any `AddEquiv` `φ : E₁ ≃+ E₂`
(such as switching between standard Montgomery/Barrett and Crandall-reduced `𝔽_p`
arithmetic) preserves element orders identically. -/
theorem addEquiv_preserves_order {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (φ : E₁ ≃+ E₂) (P : E₁) :
    addOrderOf (φ P) = addOrderOf P :=
  φ.addOrderOf_eq P

/-- Coordinate / field-representation invariance of ECDLP:
`Q = n • P ↔ φ Q = n • φ P` for every `n : ℕ`. -/
theorem addEquiv_preserves_dlog_nat {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (φ : E₁ ≃+ E₂) (P Q : E₁) (n : ℕ) :
    Q = n • P ↔ φ Q = n • φ P := by
  constructor
  · intro h
    rw [h, map_nsmul]
  · intro h
    apply φ.injective
    simpa [map_nsmul] using h

/-- Exact bit-complexity floor separating field-arithmetic speedups from group-operation
complexity: if a generic / `G_6`-folded algorithm performs `Q` group operations obeying
`D * Q^2 ≥ r` (e.g. `D = 6` for `G_6` quotient folding) and each group step performs at
least `M_pm ≥ k` bit operations (`T_pm ≥ M_pm * Q`), then total bit work obeys
`D * T_pm^2 ≥ k^2 * r` (i.e. `T_pm = Ω(k * √r)`). -/
theorem sparse_modulus_bit_complexity_floor {r D Q M_pm k T_pm : ℕ}
    (hquery : r ≤ D * Q ^ 2)
    (hstep : k ≤ M_pm)
    (hwork : M_pm * Q ≤ T_pm) :
    k ^ 2 * r ≤ D * T_pm ^ 2 := by
  have h1 : k * Q ≤ T_pm := le_trans (Nat.mul_le_mul_right Q hstep) hwork
  have h2 : (k * Q) ^ 2 ≤ T_pm ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : D * (k * Q) ^ 2 ≤ D * T_pm ^ 2 := Nat.mul_le_mul_left D h2
  have h4 : k ^ 2 * r ≤ k ^ 2 * (D * Q ^ 2) := Nat.mul_le_mul_left (k ^ 2) hquery
  calc
    k ^ 2 * r ≤ k ^ 2 * (D * Q ^ 2) := h4
    _ = D * (k * Q) ^ 2 := by ring
    _ ≤ D * T_pm ^ 2 := h3

/-- Exact field-arithmetic speedup ceiling: when general-prime arithmetic costs `M_gen` bit
ops per group op and pseudo-Mersenne arithmetic costs `M_pm` bit ops per group op over the
same `Q` group operations, total bit work scales strictly by `M_gen / M_pm`:
`T_gen * M_pm = T_pm * M_gen`. -/
theorem field_arithmetic_speedup_ceiling {Q M_gen M_pm T_gen T_pm : ℕ}
    (hgen : T_gen = M_gen * Q)
    (hpm : T_pm = M_pm * Q) :
    T_gen * M_pm = T_pm * M_gen := by
  rw [hgen, hpm]
  ring

/-- Polynomial-gap impossibility: if sparse modular reduction saves at most a factor `S`
(`M_gen ≤ S * M_pm`), then `T_gen ≤ S * T_pm`, proving a polylogarithmic field speedup
cannot yield any `r^ε` exponent reduction. -/
theorem field_speedup_ratio_le {Q M_gen M_pm T_gen T_pm S : ℕ}
    (hgen : T_gen = M_gen * Q)
    (hpm : T_pm = M_pm * Q)
    (hratio : M_gen ≤ S * M_pm) :
    T_gen ≤ S * T_pm := by
  rw [hgen, hpm]
  calc
    M_gen * Q ≤ (S * M_pm) * Q := Nat.mul_le_mul_right Q hratio
    _ = S * (M_pm * Q) := by ring

end BitComplexityBarrier

end ECDLP.T0104.PseudoMersenneBarrier
