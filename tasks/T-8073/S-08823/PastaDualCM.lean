import Mathlib

/-!
# J0-Pasta-2Cycle.2: 255-Bit Pallas & Vesta Dual CM Endomorphisms, Shared Cornacchia `v` & `2^32`-FFT Smoothness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) accompanying `verify_t8073.py`:

1. `pasta_dual_cm_disc_mod_q`: from `p + 1 - tP = q` and `4 * p = tP^2 + 3 * vP^2`,
   proves `q ∣ (tP - 2)^2 + 3 * vP^2` (explaining the explicit CM eigenvalue
   `λ_q` in `F_q`).
2. `pasta_dual_cm_disc_mod_p`: symmetrically from `q + 1 - tV = p` and
   `4 * q = tV^2 + 3 * vV^2`, proves `p ∣ (tV - 2)^2 + 3 * vV^2`.
3. `cm_endomorphism_curve_preserve`: if `ω^3 = 1` and `y^2 = x^3 + 5`, then
   `y^2 = (ω * x)^3 + 5`.
4. `cm_endomorphism_scalar_action`: in any `ZMod r`-module `E`, if a `ZMod r`-linear
   endomorphism `φ : E →ₗ[ZMod r] E` satisfies `φ G = lam • G`, then for every
   scalar `k : ZMod r`, `φ (k • G) = (k * lam) • G` and, when `lam^2 + lam + 1 = 0`,
   `φ (φ (k • G)) + φ (k • G) + k • G = 0`.
5. `pasta_255_concrete_params_and_roots`: concrete kernel certification of the exact
   255-bit Pallas and Vesta primes, `tP + tV = 2`, shared Cornacchia `v`, exact
   `v₂(p - 1) = v₂(q - 1) = 32`, generator `(-1, 2)` on `y^2 = x^3 + 5`, and
   explicit primitive cube roots `ω_p ∈ F_p`, `ω_q ∈ F_q`.
-/

namespace PastaDualCM

section AlgebraicCM

/-- **Dual CM discriminant divisibility mod `q`**:
from `p + 1 - tP = q` and `4 * p = tP^2 + 3 * vP^2`, `q ∣ (tP - 2)^2 + 3 * vP^2`. -/
theorem pasta_dual_cm_disc_mod_q (p q tP vP : ℤ)
    (hP : p + 1 - tP = q) (hnorm : 4 * p = tP ^ 2 + 3 * vP ^ 2) :
    q ∣ (tP - 2) ^ 2 + 3 * vP ^ 2 := by
  refine ⟨4, ?_⟩
  linear_combination -hnorm + 4 * hP

/-- **Dual CM discriminant divisibility mod `p`**:
from `q + 1 - tV = p` and `4 * q = tV^2 + 3 * vV^2`, `p ∣ (tV - 2)^2 + 3 * vV^2`. -/
theorem pasta_dual_cm_disc_mod_p (p q tV vV : ℤ)
    (hV : q + 1 - tV = p) (hnorm : 4 * q = tV ^ 2 + 3 * vV ^ 2) :
    p ∣ (tV - 2) ^ 2 + 3 * vV ^ 2 := by
  refine ⟨4, ?_⟩
  linear_combination -hnorm + 4 * hV

/-- **`y^2 = x^3 + 5` CM endomorphism curve preservation**:
if `ω ^ 3 = 1` and `y ^ 2 = x ^ 3 + 5`, then `y ^ 2 = (ω * x) ^ 3 + 5`. -/
theorem cm_endomorphism_curve_preserve {F : Type*} [CommRing F]
    (ω x y : F) (hω : ω ^ 3 = 1) (hon : y ^ 2 = x ^ 3 + 5) :
    y ^ 2 = (ω * x) ^ 3 + 5 := by
  calc
    y ^ 2 = x ^ 3 + 5 := hon
    _ = 1 * x ^ 3 + 5 := by ring
    _ = ω ^ 3 * x ^ 3 + 5 := by rw [hω]
    _ = (ω * x) ^ 3 + 5 := by ring

/-- **Scalar compatibility & Eisenstein annihilation of CM endomorphism**:
for any `ZMod r`-linear map `φ : E →ₗ[ZMod r] E` with `φ G = lam • G`:
(1) `φ (k • G) = (k * lam) • G` for all `k : ZMod r`, and
(2) if `lam ^ 2 + lam + 1 = 0`, then `φ (φ (k • G)) + φ (k • G) + k • G = 0`. -/
theorem cm_endomorphism_scalar_action {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod r) E]
    (φ : E →ₗ[ZMod r] E) (G : E) (lam k : ZMod r)
    (heig : φ G = lam • G) :
    φ (k • G) = (k * lam) • G ∧
      (lam ^ 2 + lam + 1 = 0 → φ (φ (k • G)) + φ (k • G) + k • G = 0) := by
  have h1 : φ (k • G) = (k * lam) • G := by
    rw [map_smul, heig, smul_smul]
  refine ⟨h1, ?_⟩
  intro hpoly
  have h2 : φ (φ (k • G)) = (k * lam ^ 2) • G := by
    rw [h1, map_smul, heig, smul_smul]
    congr 1
    ring
  rw [h2, h1]
  have hsum : (k * lam ^ 2) • G + (k * lam) • G + k • G =
      (k * (lam ^ 2 + lam + 1)) • G := by
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  rw [hsum, hpoly, mul_zero, zero_smul]

end AlgebraicCM

section ConcretePasta

def pallasP : ℤ := 2 ^ 254 + 45560315531419706090280762371685220353
def vestaQ : ℤ := 2 ^ 254 + 45560315531506369815346746415080538113
def pastaTP : ℤ := pallasP + 1 - vestaQ
def pastaTV : ℤ := vestaQ + 1 - pallasP
def pastaV : ℤ := 0x93cd3a2c8198e2690c7c095a00000001
def omegaP : ℤ := 0x2d33357cb532458ed3552a23a8554e5005270d29d19fc7d27b7fd22f0201b547
def omegaQ : ℤ := 0x6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f

/-- Concrete kernel certification of the 255-bit Pallas & Vesta primes, shared
Cornacchia `v`, exact `v₂(p-1) = v₂(q-1) = 32`, generator `(-1, 2)` membership,
and primitive cube roots `ω_p`, `ω_q`. -/
theorem pasta_255_concrete_params_and_roots :
    2 ^ 254 < pallasP ∧ pallasP < 2 ^ 255 ∧
    2 ^ 254 < vestaQ ∧ vestaQ < 2 ^ 255 ∧
    pastaTP + pastaTV = 2 ∧
    4 * pallasP = pastaTP ^ 2 + 3 * pastaV ^ 2 ∧
    4 * vestaQ = pastaTV ^ 2 + 3 * pastaV ^ 2 ∧
    (pallasP - 1) % (2 ^ 32) = 0 ∧ (pallasP - 1) % (2 ^ 33) ≠ 0 ∧
    (vestaQ - 1) % (2 ^ 32) = 0 ∧ (vestaQ - 1) % (2 ^ 33) ≠ 0 ∧
    (2 ^ 2 - ((-1) ^ 3 + 5)) % pallasP = 0 ∧
    (2 ^ 2 - ((-1) ^ 3 + 5)) % vestaQ = 0 ∧
    omegaP ≠ 1 ∧ (omegaP ^ 2 + omegaP + 1) % pallasP = 0 ∧
    omegaQ ≠ 1 ∧ (omegaQ ^ 2 + omegaQ + 1) % vestaQ = 0 := by
  decide

end ConcretePasta

end PastaDualCM
