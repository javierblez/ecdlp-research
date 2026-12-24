import Mathlib

/-!
# OPRF-VOPRF.1: RFC 9497 OPRF Unblinding, Client Obliviousness, Blinding Uniqueness & Batch VOPRF DLEQ

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. `oprf_unblind_exact`: RFC 9497 OPRF unblinding correctness
   `b⁻¹ • (k • (b • M)) = k • M` for any `b ≠ 0` in `ZMod r` (`r` prime).
2. `oprf_unblind_int`: integer-divisibility unblinding corollary
   `r ∣ (b * bInv - 1) → r ∣ (bInv * (k * b) - k)`.
3. `oprf_client_oblivious`: information-theoretic client obliviousness — for any
   `M = m • G` (`m ≠ 0`) and any blinded point `Q = q • G`, there exists a
   blinding factor `b : ZMod r` (`b ≠ 0` when `q ≠ 0`) with `b • M = Q`.
4. `oprf_client_oblivious_unique`: existence and uniqueness (`∃! b : ZMod r`) of
   the linking blinding factor for any free generator `G`.
5. `oprf_blind_unique_int`: exact integer-divisibility uniqueness modulo `r`:
   `r ∣ (b1 * m - q) → r ∣ (b2 * m - q) → r ∣ (m * mInv - 1) → r ∣ (b1 - b2)`.
6. `voprf_batch_linear_comb`: RFC 9497 `ComputeComposites` linear batch
   compression: if `∀ i, Z i = k • C i`, then
   `∑ i : Fin n, d i • Z i = k • (∑ i : Fin n, d i • C i)`.
7. `voprf_dleq_complete`: RFC 9497 Chaum–Pedersen DLEQ proof completeness
   (`s = w - c * k` satisfies `s • G + c • PK = w • G` and
   `s • M_comp + c • Z_comp = w • M_comp`).
8. `voprf_dleq_special_sound`: Chaum–Pedersen DLEQ 2-challenge special soundness.
-/

namespace OprfVoprf

section PrimeOrderGroup

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **RFC 9497 OPRF unblinding exactness**: for any nonzero blind `b : ZMod r`,
server key `k : ZMod r`, and input element `M : E`, unblinding `Z = k • (b • M)`
by `b⁻¹` recovers `k • M` identically. -/
theorem oprf_unblind_exact (b k : ZMod r) (M : E) (hb : b ≠ 0) :
    b⁻¹ • (k • (b • M)) = k • M := by
  rw [smul_smul, smul_smul]
  have hcoef : b⁻¹ * k * b = k := by
    field_simp [hb]
  rw [hcoef]

/-- **RFC 9497 OPRF client obliviousness (existence)**: for any input `M = m • G`
with `m ≠ 0` and any server-observed blinded element `Q = q • G`, there exists a
blinding factor `b : ZMod r` such that `b • M = Q` (and `q ≠ 0 → b ≠ 0`). -/
theorem oprf_client_oblivious (G M Q : E) (m q : ZMod r)
    (hm : m ≠ 0) (hM : M = m • G) (hQ : Q = q • G) :
    ∃ b : ZMod r, b • M = Q ∧ (q ≠ 0 → b ≠ 0) := by
  refine ⟨q * m⁻¹, ?_, ?_⟩
  · rw [hM, hQ, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one]
  · intro hq
    exact mul_ne_zero hq (inv_ne_zero hm)

/-- **Combined existence and uniqueness (`∃!`) of the client obliviousness witness**:
when `G` is a free generator (`c • G = 0 → c = 0`), every `(M, Q)` with `M = m • G`
(`m ≠ 0`) and `Q = q • G` has a UNIQUE linking blinding factor `b : ZMod r`. -/
theorem oprf_client_oblivious_unique (G M Q : E) (m q : ZMod r)
    (hm : m ≠ 0) (hfree : ∀ c : ZMod r, c • G = 0 → c = 0)
    (hM : M = m • G) (hQ : Q = q • G) :
    ∃! b : ZMod r, b • M = Q := by
  refine ⟨q * m⁻¹, ?_, ?_⟩
  · dsimp only
    rw [hM, hQ, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one]
  · intro b hb
    rw [hM, hQ, smul_smul] at hb
    have hz : (b * m - q) • G = 0 := by
      rw [sub_smul, hb, sub_self]
    have h0 : b * m - q = 0 := hfree _ hz
    have hbm : b * m = q := by linear_combination h0
    calc
      b = b * (m * m⁻¹) := by rw [mul_inv_cancel₀ hm, mul_one]
      _ = (b * m) * m⁻¹ := by ring
      _ = q * m⁻¹ := by rw [hbm]

/-- **RFC 9497 Batch VOPRF linear compression (`ComputeComposites`)**:
if `Z i = k • C i` for all `i : Fin n`, then for any challenge weights
`d : Fin n → ZMod r`, the composite pair `(∑ i, d i • C i, ∑ i, d i • Z i)`
satisfies the exact same discrete-log relation `Z_comp = k • M_comp`. -/
theorem voprf_batch_linear_comb {n : ℕ} (k : ZMod r)
    (C Z : Fin n → E) (d : Fin n → ZMod r)
    (heval : ∀ i : Fin n, Z i = k • C i) :
    (∑ i : Fin n, d i • Z i) = k • (∑ i : Fin n, d i • C i) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [heval i, smul_smul, smul_smul, mul_comm]

/-- **RFC 9497 Chaum–Pedersen DLEQ proof completeness**:
for `PK = k • G`, `Z_comp = k • M_comp`, nonce `w`, challenge `c`, and
response `s = w - c * k`, the verifier reconstructs `t₂ = s • G + c • PK = w • G`
and `t₃ = s • M_comp + c • Z_comp = w • M_comp`. -/
theorem voprf_dleq_complete (G PK M_comp Z_comp : E) (k w c s : ZMod r)
    (hPK : PK = k • G) (hZ : Z_comp = k • M_comp) (hs : s = w - c * k) :
    s • G + c • PK = w • G ∧ s • M_comp + c • Z_comp = w • M_comp := by
  subst hPK hZ hs
  constructor
  · rw [sub_smul, mul_smul, sub_add_cancel]
  · rw [sub_smul, mul_smul, sub_add_cancel]

/-- **Chaum–Pedersen DLEQ 2-challenge special soundness**:
if two accepting transcripts `(c₁, s₁)` and `(c₂, s₂)` with `c₁ ≠ c₂` share the
same commitments `(t₂, t₃)`, then the extracted witness `k* = (s₁ - s₂) * (c₂ - c₁)⁻¹`
simultaneously satisfies `PK = k* • G` and `Z_comp = k* • M_comp`. -/
theorem voprf_dleq_special_sound (G PK M_comp Z_comp t₂ t₃ : E)
    (c₁ c₂ s₁ s₂ : ZMod r) (hne : c₁ ≠ c₂)
    (h1g : s₁ • G + c₁ • PK = t₂) (h2g : s₂ • G + c₂ • PK = t₂)
    (h1m : s₁ • M_comp + c₁ • Z_comp = t₃) (h2m : s₂ • M_comp + c₂ • Z_comp = t₃) :
    let k_star : ZMod r := (s₁ - s₂) * (c₂ - c₁)⁻¹
    PK = k_star • G ∧ Z_comp = k_star • M_comp := by
  intro k_star
  have hcd : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · have hdiff : (c₂ - c₁) • PK = (s₁ - s₂) • G := by
      have hsub : (s₁ • G + c₁ • PK) - (s₂ • G + c₂ • PK) = 0 := by
        rw [h1g, h2g, sub_self]
      rw [sub_smul, sub_smul]
      calc
        c₂ • PK - c₁ • PK = (s₁ • G - s₂ • G) - ((s₁ • G + c₁ • PK) - (s₂ • G + c₂ • PK)) := by abel
        _ = (s₁ • G - s₂ • G) - 0 := by rw [hsub]
        _ = s₁ • G - s₂ • G := by abel
    have hinv := congrArg (fun x : E => (c₂ - c₁)⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hcd, one_smul, smul_smul, mul_comm] at hinv
    exact hinv
  · have hdiff : (c₂ - c₁) • Z_comp = (s₁ - s₂) • M_comp := by
      have hsub : (s₁ • M_comp + c₁ • Z_comp) - (s₂ • M_comp + c₂ • Z_comp) = 0 := by
        rw [h1m, h2m, sub_self]
      rw [sub_smul, sub_smul]
      calc
        c₂ • Z_comp - c₁ • Z_comp =
            (s₁ • M_comp - s₂ • M_comp) - ((s₁ • M_comp + c₁ • Z_comp) - (s₂ • M_comp + c₂ • Z_comp)) := by abel
        _ = (s₁ • M_comp - s₂ • M_comp) - 0 := by rw [hsub]
        _ = s₁ • M_comp - s₂ • M_comp := by abel
    have hinv := congrArg (fun x : E => (c₂ - c₁)⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hcd, one_smul, smul_smul, mul_comm] at hinv
    exact hinv

end PrimeOrderGroup

section IntegerDivisibility

/-- **Integer-divisibility uniqueness of the OPRF blinding factor modulo `r`**:
if `r ∣ (b1 * m - q)`, `r ∣ (b2 * m - q)`, and `r ∣ (m * mInv - 1)`,
then `r ∣ (b1 - b2)`. -/
theorem oprf_blind_unique_int (r b1 b2 m q mInv : ℤ)
    (h1 : r ∣ b1 * m - q) (h2 : r ∣ b2 * m - q) (hinv : r ∣ m * mInv - 1) :
    r ∣ b1 - b2 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  rcases hinv with ⟨ki, hki⟩
  refine ⟨mInv * (k1 - k2) - (b1 - b2) * ki, ?_⟩
  linear_combination mInv * (hk1 - hk2) - (b1 - b2) * hki

/-- **Integer-divisibility OPRF unblinding corollary**:
if `r ∣ (b * bInv - 1)`, then `r ∣ (bInv * (k * b) - k)`. -/
theorem oprf_unblind_int (r b bInv k : ℤ) (hb : r ∣ b * bInv - 1) :
    r ∣ bInv * (k * b) - k := by
  rcases hb with ⟨q, hq⟩
  refine ⟨k * q, ?_⟩
  linear_combination k * hq

end IntegerDivisibility

end OprfVoprf
