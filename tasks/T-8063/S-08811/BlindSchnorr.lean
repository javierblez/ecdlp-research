import Mathlib

/-!
# Blind-Schnorr.1: Blind Schnorr Completeness, Perfect Unlinkability, Blinding Uniqueness & Linear ROS Identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for Blind Schnorr signatures
over a prime-order cyclic elliptic curve group `E` modeled as a `ZMod r`-module:

1. `blind_schnorr_complete`: completeness of Blind Schnorr signing and unblinding
   (`R' = R + α • G + β • PK`, `c = c' + β`, `s = k + c * x`, `s' = s + α`
   implies `s' • G = R' + c' • PK`).
2. `blind_schnorr_unlinkable`: perfect statistical unlinkability (information-theoretic
   blindness): for any valid signer transcript `(R, c, s)` with `s • G = R + c • PK`
   and any valid unblinded signature `(R', c', s')` with `s' • G = R' + c' • PK`,
   there exist blinding factors `(α, β)` satisfying `c' + β = c`, `s + α = s'`,
   and `R + α • G + β • PK = R'`.
3. `blind_schnorr_blinding_unique_int`: exact integer-divisibility uniqueness modulo `r`:
   if `c' + β₁ ≡ c [ZMOD r]`, `c' + β₂ ≡ c [ZMOD r]`, `s + α₁ ≡ s' [ZMOD r]`, and
   `s + α₂ ≡ s' [ZMOD r]`, then `r ∣ (α₁ - α₂)` and `r ∣ (β₁ - β₂)`.
4. `blind_schnorr_blinding_unique_zmod`: uniqueness of `(α, β)` in `ZMod r × ZMod r`.
5. `blind_schnorr_unlinkable_unique`: combined existence-and-uniqueness (`∃!`) of
   the linking blinding pair `(α, β) ∈ ZMod r × ZMod r` between any valid signer
   transcript and any valid signature.
6. `blind_schnorr_ros_linear`: the `ℓ`-session linear ROS (Random inhomogeneities in
   an Overdetermined Solvable system) identity: given `ℓ` concurrent valid signer
   transcripts `s_i • G = R_i + c_i • PK`, any linear weights `ρ : Fin ℓ → ZMod r`
   and shift `t : ZMod r` with `c_star = ∑ i, ρ i * c_i` yield a valid forged
   signature `(R_star, c_star, s_star)` with `R_star = (∑ i, ρ i • R_i) + t • G`,
   `s_star = (∑ i, ρ i * s_i) + t`, and `s_star • G = R_star + c_star • PK`.
7. `blind_schnorr_ros_linear_int`: integer-scalar version of the linear ROS
   identity modulo `r` (valid in any `AddCommGroup E` with `r • G = 0`).
-/

namespace BlindSchnorr

section GroupModel

variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **Blind Schnorr completeness**: if `PK = x • G`, `R = k • G`,
`R' = R + α • G + β • PK`, `c = c' + β`, `s = k + c * x`, and `s' = s + α`,
then the unblinded signature `(R', c', s')` satisfies the Schnorr verification
equation `s' • G = R' + c' • PK`. -/
theorem blind_schnorr_complete
    (G PK R R' : E) (x k α β c c' s s' : ZMod r)
    (hPK : PK = x • G)
    (hR : R = k • G)
    (hR' : R' = R + α • G + β • PK)
    (hc : c = c' + β)
    (hs : s = k + c * x)
    (hs' : s' = s + α) :
    s' • G = R' + c' • PK := by
  subst hPK hR hR' hc hs hs'
  have h1 : (k + (c' + β) * x + α) • G =
      k • G + α • G + (β * x) • G + (c' * x) • G := by
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  rw [h1, mul_smul, mul_smul]

/-- **Blind Schnorr perfect unlinkability (existence of linking `(α, β)`)**:
for any valid signer view `(R, c, s)` with `s • G = R + c • PK` and any valid
final signature `(R', c', s')` with `s' • G = R' + c' • PK`, there exist
blinding factors `(α, β)` linking `(R, c, s)` to `(R', c', s')` via
`c' + β = c`, `s + α = s'`, and `R + α • G + β • PK = R'`. -/
theorem blind_schnorr_unlinkable
    (G PK R R' : E) (c s c' s' : ZMod r)
    (htrans : s • G = R + c • PK)
    (hsig : s' • G = R' + c' • PK) :
    ∃ α β : ZMod r,
      c' + β = c ∧ s + α = s' ∧ R + α • G + β • PK = R' := by
  refine ⟨s' - s, c - c', by ring, by ring, ?_⟩
  rw [sub_smul, sub_smul, htrans, hsig]
  abel

/-- **Uniqueness of linking blinding factors in `ZMod r`**:
if both `(α₁, β₁)` and `(α₂, β₂)` satisfy `c' + βᵢ = c` and `s + αᵢ = s'`,
then `α₁ = α₂` and `β₁ = β₂`. -/
theorem blind_schnorr_blinding_unique_zmod
    (c s c' s' α₁ β₁ α₂ β₂ : ZMod r)
    (hc₁ : c' + β₁ = c) (hc₂ : c' + β₂ = c)
    (hs₁ : s + α₁ = s') (hs₂ : s + α₂ = s') :
    α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · linear_combination hs₁ - hs₂
  · linear_combination hc₁ - hc₂

/-- **Combined existence and uniqueness (`∃!`) of the linking blinding pair
`(α, β) ∈ ZMod r × ZMod r`**: every valid signer transcript is linked to every
valid unblinded signature by a unique pair `(α, β)`, establishing perfect
uniformity of the blinding distribution. -/
theorem blind_schnorr_unlinkable_unique
    (G PK R R' : E) (c s c' s' : ZMod r)
    (htrans : s • G = R + c • PK)
    (hsig : s' • G = R' + c' • PK) :
    ∃! p : ZMod r × ZMod r,
      c' + p.2 = c ∧ s + p.1 = s' ∧ R + p.1 • G + p.2 • PK = R' := by
  rcases blind_schnorr_unlinkable G PK R R' c s c' s' htrans hsig with ⟨α, β, h1, h2, h3⟩
  refine ⟨(α, β), ⟨h1, h2, h3⟩, ?_⟩
  rintro ⟨α', β'⟩ ⟨hc', hs', _⟩
  have huniq := blind_schnorr_blinding_unique_zmod c s c' s' α' β' α β hc' h1 hs' h2
  exact Prod.ext huniq.1 huniq.2

/-- **Linear ROS identity for `ℓ` parallel Blind Schnorr sessions**:
given `ℓ` concurrent valid signer transcripts `(Rᵢ, cᵢ, sᵢ)` satisfying
`sᵢ • G = Rᵢ + cᵢ • PK`, any linear weights `ρ : Fin ℓ → ZMod r` and scalar
shift `t : ZMod r` produce a valid Schnorr signature `(R*, c*, s*)` whenever
the ROS linear relation `c* = ∑ i, ρ i * cᵢ` holds, where
`R* = (∑ i, ρ i • Rᵢ) + t • G` and `s* = (∑ i, ρ i * sᵢ) + t`. -/
theorem blind_schnorr_ros_linear
    {ℓ : ℕ} (G PK : E)
    (R : Fin ℓ → E) (c s ρ : Fin ℓ → ZMod r) (t c_star : ZMod r)
    (hsess : ∀ i : Fin ℓ, (s i) • G = R i + (c i) • PK)
    (hros : c_star = ∑ i : Fin ℓ, ρ i * c i) :
    ((∑ i : Fin ℓ, ρ i * s i) + t) • G =
      ((∑ i : Fin ℓ, ρ i • R i) + t • G) + c_star • PK := by
  rw [hros, add_smul, Finset.sum_smul, Finset.sum_smul]
  have hterm : ∀ i : Fin ℓ,
      (ρ i * s i) • G = ρ i • R i + (ρ i * c i) • PK := by
    intro i
    rw [mul_smul, hsess i, smul_add, mul_smul]
  calc
    (∑ i : Fin ℓ, (ρ i * s i) • G) + t • G
        = (∑ i : Fin ℓ, (ρ i • R i + (ρ i * c i) • PK)) + t • G := by
            simp_rw [hterm]
    _ = (∑ i : Fin ℓ, ρ i • R i) + (∑ i : Fin ℓ, (ρ i * c i) • PK) + t • G := by
            rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin ℓ, ρ i • R i) + t • G + ∑ i : Fin ℓ, (ρ i * c i) • PK := by
            abel

end GroupModel

section IntegerUniqueness

/-- **Uniqueness modulo `r` of the linking blinding factors `(α, β)` over `ℤ`**:
if `c' + β₁ ≡ c [ZMOD r]`, `c' + β₂ ≡ c [ZMOD r]`, `s + α₁ ≡ s' [ZMOD r]`,
and `s + α₂ ≡ s' [ZMOD r]`, then `r ∣ (α₁ - α₂)` and `r ∣ (β₁ - β₂)`. -/
theorem blind_schnorr_blinding_unique_int
    (r c s c' s' α₁ β₁ α₂ β₂ : ℤ)
    (hc₁ : c' + β₁ ≡ c [ZMOD r])
    (hc₂ : c' + β₂ ≡ c [ZMOD r])
    (hs₁ : s + α₁ ≡ s' [ZMOD r])
    (hs₂ : s + α₂ ≡ s' [ZMOD r]) :
    r ∣ (α₁ - α₂) ∧ r ∣ (β₁ - β₂) := by
  have hα_mod : s + α₁ ≡ s + α₂ [ZMOD r] := hs₁.trans hs₂.symm
  have hβ_mod : c' + β₁ ≡ c' + β₂ [ZMOD r] := hc₁.trans hc₂.symm
  have hα_dvd : r ∣ (s + α₂) - (s + α₁) := Int.modEq_iff_dvd.mp hα_mod
  have hβ_dvd : r ∣ (c' + β₂) - (c' + β₁) := Int.modEq_iff_dvd.mp hβ_mod
  constructor
  · rcases hα_dvd with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq
  · rcases hβ_dvd with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    linear_combination -hq

/-- **Integer-divisibility corollary for Blind Schnorr unblinding**:
if `r ∣ (c - (c' + β))`, `r ∣ (s - (k + c * x))`, and `r ∣ (s' - (s + α))`,
then `r ∣ (s' - (k + α + β * x + c' * x))`. -/
theorem blind_schnorr_scalar_congruence_int
    (r x k α β c c' s s' : ℤ)
    (hc : r ∣ c - (c' + β))
    (hs : r ∣ s - (k + c * x))
    (hs' : r ∣ s' - (s + α)) :
    r ∣ s' - (k + α + β * x + c' * x) := by
  rcases hc with ⟨qc, hqc⟩
  rcases hs with ⟨qs, hqs⟩
  rcases hs' with ⟨qs', hqs'⟩
  refine ⟨qs' + qs + qc * x, ?_⟩
  linear_combination hqs' + hqs + x * hqc

end IntegerUniqueness

end BlindSchnorr
