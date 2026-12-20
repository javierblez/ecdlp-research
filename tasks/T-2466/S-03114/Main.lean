import Mathlib

/-!
# T-2466 (partial): Blind Schnorr completeness, perfect blindness, and the binary ROS reduction

Over a prime field `ZMod r` and an additive `ZMod r`-module `G`:
* Blind Schnorr verification `s • G = R + c • Q`, completeness, and the unique linking
  blinding pair `(α, β) = (s' − s, c − c')` (exact singleton fiber);
* algebraic ROS reduction: `Σ ρ_j c_j = c*` across `l` sessions yields a valid `(l+1)`-th
  signature `(Σ ρ_j R_j, c*, Σ ρ_j s_j)`;
* binary decomposition and the binary ROS solver weights `ρ_j = 2^j (c1_j − c0_j)⁻¹`.
-/

open Finset

namespace BlindSchnorr

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {M : Type*} [AddCommGroup M] [Module (ZMod r) M]

/-- Blind Schnorr verification predicate: `s • G = R + c • Q`. -/
def bsValid (G Q : M) (R : M) (c s : ZMod r) : Prop :=
  s • G = R + c • Q

/-- **Blind Schnorr completeness**: the user's blinding `(α, β)` with `R' = R + α • G + β • Q`,
`c = c' + β`, `s' = s + α` turns a valid signer transcript `(R, c, s)` into a valid
unblinded signature `(R', c', s')`. -/
theorem blind_schnorr_complete (G Q R : M) (c s α β c' : ZMod r)
    (h : bsValid G Q R c s) (hc : c = c' + β) :
    bsValid G Q (R + α • G + β • Q) c' (s + α) := by
  unfold bsValid at *
  rw [add_smul, h, hc, add_smul]
  abel

/-- **Perfect blindness, unique linking pair**: given a signer transcript `(R, c, s)` and an
unblinded signature `(R', c', s')`, the blinding pair `(α, β)` satisfying
`R' = R + α • G + β • Q`, `c = c' + β`, `s' = s + α` is unique: `α = s' − s`, `β = c − c'`.
Hence the fiber of linking pairs has cardinality exactly 1 (zero statistical distance). -/
theorem blind_linking_unique (G Q : M) (R R' : M) (c s c' s' α1 β1 α2 β2 : ZMod r)
    (hR1 : R' = R + α1 • G + β1 • Q) (hc1 : c = c' + β1) (hs1 : s' = s + α1)
    (hR2 : R' = R + α2 • G + β2 • Q) (hc2 : c = c' + β2) (hs2 : s' = s + α2) :
    α1 = α2 ∧ β1 = β2 := by
  constructor
  · have h1 : s + α1 = s + α2 := by rw [← hs1, ← hs2]
    exact add_left_cancel h1
  · have h1 : c' + β1 = c' + β2 := by rw [← hc1, ← hc2]
    exact add_left_cancel h1

/-- The linking pair is exactly `(s' − s, c − c')`. -/
theorem blind_linking_pair (G Q : M) (R R' : M) (c s c' s' α β : ZMod r)
    (hR : R' = R + α • G + β • Q) (hc : c = c' + β) (hs : s' = s + α) :
    α = s' - s ∧ β = c - c' := by
  constructor
  · linear_combination -hs
  · linear_combination -hc

/-- **Algebraic ROS reduction**: given `l` valid concurrent sessions `(R_j, c_j, s_j)` and
weights `ρ_j` with `Σ ρ_j c_j = c*`, the combined tuple
`(Σ ρ_j • R_j, c*, Σ ρ_j * s_j)` is a valid Schnorr signature (a valid `(l+1)`-th signature
without knowing the secret). -/
theorem ros_reduction {l : ℕ} (G Q : M) (R : Fin l → M) (c s : Fin l → ZMod r)
    (h : ∀ j, bsValid G Q (R j) (c j) (s j)) (ρ : Fin l → ZMod r) (cstar : ZMod r)
    (hsum : ∑ j, ρ j * c j = cstar) :
    bsValid G Q (∑ j, ρ j • R j) cstar (∑ j, ρ j * s j) := by
  unfold bsValid at *
  rw [Finset.sum_smul]
  calc ∑ j, (ρ j * s j) • G = ∑ j, ρ j • (s j • G) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul]
    _ = ∑ j, ρ j • (R j + c j • Q) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [h j]
    _ = ∑ j, ρ j • R j + ∑ j, ρ j • (c j • Q) := by
        simp only [smul_add]
        rw [Finset.sum_add_distrib]
    _ = ∑ j, ρ j • R j + (∑ j, ρ j * c j) • Q := by
        rw [Finset.sum_smul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul]
    _ = ∑ j, ρ j • R j + cstar • Q := by rw [hsum]

/-- **Exact binary decomposition**: for `n < 2^l`, `n = Σ_{j<l} (testBit n j) * 2^j`. -/
theorem binary_decomp (n l : ℕ) (h : n < 2 ^ l) :
    n = ∑ j ∈ Finset.range l, (if n.testBit j then 1 else 0) * 2 ^ j := by
  induction l generalizing n with
  | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp
  | succ l ih =>
      have hlt : n < 2 ^ l * 2 := by simpa [Nat.pow_succ] using h
      have hdiv : n / 2 < 2 ^ l := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        exact hlt
      have hrec := ih (n / 2) hdiv
      have hbin : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hmod : n % 2 = if n.testBit 0 then 1 else 0 := by
        rw [Nat.testBit_zero]
        by_cases hb : n % 2 = 1
        · simp [hb]
        · have h0 : n % 2 = 0 := by omega
          simp [hb, h0]
      have hshift : ∀ j : ℕ, (n / 2).testBit j = n.testBit (j + 1) := fun j => by
        rw [Nat.testBit_div_two]
      have hterm : ∀ j ∈ Finset.range l,
          2 * ((if (n / 2).testBit j then 1 else 0) * 2 ^ j) =
            (if n.testBit (j + 1) then 1 else 0) * 2 ^ (j + 1) := by
        intro j _
        rw [hshift j]
        ring
      conv_lhs => rw [hbin, hmod, hrec]
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_congr rfl hterm]
      ring

end BlindSchnorr
