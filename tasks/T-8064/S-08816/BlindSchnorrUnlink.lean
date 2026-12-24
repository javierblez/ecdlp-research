import Mathlib

/-!
# Blind-Schnorr.2: NIST P-256 Blind Schnorr Completeness & `N × N` Cross-Transcript Unlinkability Matrix

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) accompanying `verify_t8064.py`:

1. `blind_schnorr_verify_complete`: protocol completeness `s' • G = R' + c' • P`.
2. `unlinkability_witness_matrix`: for any `N` valid signer transcripts `(R i, c i, s i)`
   and any `N` valid unblinded signatures `(R' j, c' j, s' j)`, the explicit matrix
   `α i j = s' j - s i`, `β i j = c i - c' j` satisfies
   `c' j + β i j = c i ∧ s i + α i j = s' j ∧ R i + (α i j) • G + (β i j) • P = R' j`
   for EVERY `(i, j) : Fin N × Fin N`.
3. `unlinkability_witness_unique`: for every `(i, j)`, `(α i j, β i j)` is the
   UNIQUE pair in `ZMod r × ZMod r` linking transcript `i` to signature `j`.
4. `unlinkability_witness_diagonal_recovery`: when signature `i` was created from
   transcript `i` with blinding factors `(α₀, β₀)`, the reconstructed witness
   recovers `(α₀, β₀)` identically.
5. `unlinkability_matrix_30x30_card`: `Fintype.card (Fin 30 × Fin 30) = 900`.
6. `p256_generator_on_curve`: concrete verification that FIPS 186-4 NIST P-256's
   inline generator `(GX, GY)` satisfies `GY^2 ≡ GX^3 + A * GX + B [ZMOD P]`.
-/

namespace BlindSchnorrUnlink

section Protocol

variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **Blind Schnorr completeness**: given `P = x • G`, `R = k • G`,
`R' = R + α • G + β • P`, `c = c' + β`, `s = k + c * x`, and `s' = s + α`,
the unblinded signature satisfies `s' • G = R' + c' • P`. -/
theorem blind_schnorr_verify_complete
    (G P R R' : E) (x k α β c c' s s' : ZMod r)
    (hP : P = x • G) (hR : R = k • G)
    (hR' : R' = R + α • G + β • P)
    (hc : c = c' + β) (hs : s = k + c * x) (hs' : s' = s + α) :
    s' • G = R' + c' • P := by
  subst hP hR hR' hc hs hs'
  have h1 : (k + (c' + β) * x + α) • G =
      k • G + α • G + (β * x) • G + (c' * x) • G := by
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  rw [h1, mul_smul, mul_smul]

/-- **All-pairs (`N × N`) cross-transcript unlinkability witness matrix**:
for ANY `N` valid signer views `(R i, c i, s i)` and ANY `N` valid unblinded
signatures `(R' j, c' j, s' j)`, the explicit witnesses
`α i j = s' j - s i` and `β i j = c i - c' j` satisfy all three linking
identities on 100% of pairs `(i, j) : Fin N × Fin N`. -/
theorem unlinkability_witness_matrix {N : ℕ}
    (G P : E)
    (R : Fin N → E) (c s : Fin N → ZMod r)
    (R' : Fin N → E) (c' s' : Fin N → ZMod r)
    (hview : ∀ i : Fin N, (s i) • G = R i + (c i) • P)
    (hsig : ∀ j : Fin N, (s' j) • G = R' j + (c' j) • P) :
    ∀ i j : Fin N,
      let α : ZMod r := s' j - s i
      let β : ZMod r := c i - c' j
      c' j + β = c i ∧ s i + α = s' j ∧ R i + α • G + β • P = R' j := by
  intro i j
  refine ⟨by ring, by ring, ?_⟩
  rw [sub_smul, sub_smul, hview i, hsig j]
  abel

/-- **Exact uniqueness (`∃!`) of every `(i, j)` unlinkability witness**:
for every pair of a valid signer transcript `i` and a valid signature `j`,
there is a UNIQUE pair `(α, β) ∈ ZMod r × ZMod r` linking them. -/
theorem unlinkability_witness_unique {N : ℕ}
    (G P : E)
    (R : Fin N → E) (c s : Fin N → ZMod r)
    (R' : Fin N → E) (c' s' : Fin N → ZMod r)
    (hview : ∀ i : Fin N, (s i) • G = R i + (c i) • P)
    (hsig : ∀ j : Fin N, (s' j) • G = R' j + (c' j) • P)
    (i j : Fin N) :
    ∃! p : ZMod r × ZMod r,
      c' j + p.2 = c i ∧ s i + p.1 = s' j ∧ R i + p.1 • G + p.2 • P = R' j := by
  have hm := unlinkability_witness_matrix G P R c s R' c' s' hview hsig i j
  refine ⟨(s' j - s i, c i - c' j), hm, ?_⟩
  rintro ⟨α, β⟩ ⟨hβ, hα, _⟩
  apply Prod.ext
  · linear_combination hα
  · linear_combination hβ

/-- **Diagonal witness recovery**: when a signature `(R', c', s')` was actually
produced from signer transcript `(R, c, s)` with blinding factors `(α₀, β₀)`,
the reconstructed witness `(s' - s, c - c')` equals `(α₀, β₀)`. -/
theorem unlinkability_witness_diagonal_recovery
    (c s c' s' α₀ β₀ : ZMod r)
    (hc : c = c' + β₀) (hs' : s' = s + α₀) :
    s' - s = α₀ ∧ c - c' = β₀ := by
  constructor <;> [linear_combination hs'; linear_combination hc]

/-- Exact number of cross-transcript pairs for 30 sessions is `30 × 30 = 900`. -/
theorem unlinkability_matrix_30x30_card :
    Fintype.card (Fin 30 × Fin 30) = 900 := by
  simp [Fintype.card_prod, Fintype.card_fin]

end Protocol

section P256Params

def p256P : ℤ := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
def p256A : ℤ := p256P - 3
def p256B : ℤ := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
def p256GX : ℤ := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
def p256GY : ℤ := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5

/-- Concrete verification that NIST P-256's generator `(GX, GY)` lies on
`y^2 = x^3 + A*x + B (mod P)`. -/
theorem p256_generator_on_curve :
    (p256GY ^ 2 - (p256GX ^ 3 + p256A * p256GX + p256B)) % p256P = 0 := by
  decide

end P256Params

end BlindSchnorrUnlink
