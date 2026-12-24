import Mathlib

/-!
# T-8048 companion: exponential ElGamal homomorphism and CDH-to-Squaring-CDH reductions

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for:

1. `elgamal_pair_homomorphism` and `elgamal_list_homomorphism`: additive
   homomorphism of exponential ElGamal ciphertexts
   `egEnc G Q k v = (k • G, v • G + k • Q)`;
2. `cdh_from_squaring_cdh`: the 3-call polarization reduction
   `(2⁻¹) • ((((a+b)^2 - a^2 - b^2)) • G) = (a*b) • G`;
3. `cdh_from_squaring_cdh_two_call`: the 2-call polarization reduction
   `(4⁻¹) • ((((a+b)^2 - (a-b)^2)) • G) = (a*b) • G`;
4. `polarization_two_call_identity`: the integer divisibility identity
   `r ∣ (4*uInv - 1) -> r ∣ (uInv * ((a+b)^2 - (a-b)^2) - a*b)`;
5. `ecdlp_random_self_reducible`: ECDLP random self-reducibility over a
   prime-order cyclic module, recovering `x = s⁻¹*(x' - t)` from an oracle
   response on the randomized instance `[s]Q + [t]G`.
-/

namespace ElGamalCDH

section ElGamal

variable {E : Type*} [AddCommGroup E]

/-- Exponential ElGamal encryption of vote `v` with nonce `k` and public key
`Q`: `(R, S) = ([k]G, [v]G + [k]Q)`. -/
def egEnc (G Q : E) (k v : ℤ) : E × E :=
  (k • G, v • G + k • Q)

/-- Componentwise ciphertext addition. -/
def cadd (c₁ c₂ : E × E) : E × E :=
  (c₁.1 + c₂.1, c₁.2 + c₂.2)

/-- Pairwise ElGamal homomorphism. -/
theorem elgamal_pair_homomorphism (G Q : E) (k1 v1 k2 v2 : ℤ) :
    cadd (egEnc G Q k1 v1) (egEnc G Q k2 v2) =
      egEnc G Q (k1 + k2) (v1 + v2) := by
  apply Prod.ext
  · dsimp only [cadd, egEnc]
    rw [add_smul]
  · dsimp only [cadd, egEnc]
    rw [add_smul, add_smul]
    abel

/-- Folded ElGamal encryption of a list of `(k, v)` pairs. -/
theorem elgamal_list_homomorphism (G Q : E) (pairs : List (ℤ × ℤ)) :
    (pairs.foldl (fun acc kv => cadd acc (egEnc G Q kv.1 kv.2)) (0, 0)) =
      egEnc G Q ((pairs.map Prod.fst).sum) ((pairs.map Prod.snd).sum) := by
  have haux : ∀ (k0 v0 : ℤ) (pairs : List (ℤ × ℤ)),
      (pairs.foldl (fun acc kv => cadd acc (egEnc G Q kv.1 kv.2))
        (egEnc G Q k0 v0)) =
      egEnc G Q (k0 + (pairs.map Prod.fst).sum)
        (v0 + (pairs.map Prod.snd).sum) := by
    intro k0 v0 pairs
    induction pairs generalizing k0 v0 with
    | nil =>
        simp
    | cons p rest ih =>
        rw [List.foldl_cons]
        have hstep : cadd (egEnc G Q k0 v0) (egEnc G Q p.1 p.2) =
            egEnc G Q (k0 + p.1) (v0 + p.2) :=
          elgamal_pair_homomorphism G Q k0 v0 p.1 p.2
        rw [hstep, ih (k0 + p.1) (v0 + p.2)]
        simp only [List.map_cons, List.sum_cons]
        ring
  have hinit : (0 : E × E) = egEnc G Q 0 0 := by
    apply Prod.ext <;> simp [egEnc]
  change List.foldl (fun acc kv => cadd acc (egEnc G Q kv.1 kv.2))
    (0 : E × E) pairs = _
  rw [hinit]
  simpa using haux 0 0 pairs

end ElGamal

section Polarization

variable {r : ℕ} [Fact r.Prime]

/-- **3-call CDH-from-Squaring-CDH polarization reduction**: if a squaring
oracle returns `[x^2]G` on `[x]G`, then `S(a+b) - S(a) - S(b) = [2ab]G`, and
multiplying by `2⁻¹` gives `[ab]G`. -/
theorem cdh_from_squaring_cdh {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (a b : ZMod r) (h2 : (2 : ZMod r) ≠ 0) :
    ((2 : ZMod r)⁻¹) •
        ((((a + b) ^ 2 - a ^ 2 - b ^ 2 : ZMod r)) • G) = (a * b) • G := by
  have hcoef : (2 : ZMod r)⁻¹ * ((a + b) ^ 2 - a ^ 2 - b ^ 2) = a * b := by
    field_simp [h2]
    ring
  rw [smul_smul, hcoef]

/-- **2-call CDH-from-Squaring-CDH polarization reduction**:
`S(a+b) - S(a-b) = [4ab]G`, and multiplying by `4⁻¹` gives `[ab]G`. -/
theorem cdh_from_squaring_cdh_two_call {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (a b : ZMod r) (h4 : (4 : ZMod r) ≠ 0) :
    ((4 : ZMod r)⁻¹) •
        ((((a + b) ^ 2 - (a - b) ^ 2 : ZMod r)) • G) = (a * b) • G := by
  have hcoef : (4 : ZMod r)⁻¹ * ((a + b) ^ 2 - (a - b) ^ 2) = a * b := by
    field_simp [h4]
    ring
  rw [smul_smul, hcoef]

/-- **2-call polarization integer divisibility identity**:
if `r ∣ (4*uInv - 1)`, then
`r ∣ (uInv * ((a+b)^2 - (a-b)^2) - a*b)`. -/
theorem polarization_two_call_identity (r : ℤ) (a b uInv : ℤ)
    (hu : r ∣ 4 * uInv - 1) :
    r ∣ uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b := by
  rcases hu with ⟨q, hq⟩
  refine ⟨a * b * q, ?_⟩
  rw [show uInv * ((a + b) ^ 2 - (a - b) ^ 2) - a * b =
      a * b * (4 * uInv - 1) by ring, hq]
  ring

end Polarization

section RandomSelfReduction

variable {r : ℕ} [Fact r.Prime]

/-- **ECDLP random self-reducibility**: if `Q = [x]G`, `G` is a free
generator (`c • G = 0 -> c = 0`), and a solver returns `x'` on the randomized
instance `[s]Q + [t]G = [x']G` with `s ≠ 0`, then `x = s⁻¹(x' - t)`. -/
theorem ecdlp_random_self_reducible {E : Type*} [AddCommGroup E]
    [Module (ZMod r) E] (G Q : E) (x s t x' : ZMod r) (hs : s ≠ 0)
    (hfree : ∀ c : ZMod r, c • G = 0 -> c = 0)
    (hQ : Q = x • G) (hQ' : s • Q + t • G = x' • G) :
    x = s⁻¹ * (x' - t) := by
  have hscalar : (s * x + t) • G = x' • G := by
    calc
      (s * x + t) • G = (s * x) • G + t • G := by rw [add_smul]
      _ = s • (x • G) + t • G := by rw [← smul_smul]
      _ = s • Q + t • G := by rw [← hQ]
      _ = x' • G := hQ'
  have h_eq : s * x + t = x' := by
    have hz : (s * x + t - x') • G = 0 := by
      rw [sub_smul, hscalar, sub_self]
    have h0 : s * x + t - x' = 0 := hfree _ hz
    linear_combination h0
  rw [← h_eq]
  field_simp [hs]
  ring

end RandomSelfReduction

end ElGamalCDH
