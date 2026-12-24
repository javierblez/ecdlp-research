import Mathlib

/-!
# T-7985 companion: Schnorr adaptor signature atomic-swap algebra

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the two-party Schnorr adaptor atomic swap on secp256k1:

1. `adaptor_presig_verifies`: if `P = d • G`, `R = k • G`, and
   `sTilde = k + e * d`, then `sTilde • G = R + e • P`.
2. `adaptor_completion_verifies`: with `T = t • G`, completing
   `s = sTilde + t` gives `s • G = (R + T) + e • P`.
3. `adaptor_extract_secret`: from `s = sTilde + t`, the difference
   `s - sTilde` equals `t` (and modulo an exact order-`r` group yields the
   group extraction `(s - sTilde) • G = T`).
4. `bob_completion_transfer`: if Bob has valid pre-signature
   `sBTilde • G = RB + eB • PB` and Alice's completed signature exposes
   `t = (sA - sATilde)` with `(sA - sATilde) • G = T`, then
   `(sBTilde + t) • G = (RB + T) + eB • PB`.
5. `secp256k1_curve_endomorphism`: cube-root endomorphism on `y^2 = x^3 + 7`.
-/

namespace AdaptorSwap

section GroupAlgebra

variable {G : Type*} [AddCommGroup G]

/-- Adaptor pre-signature verification: `sTilde = k + e*d` gives
`sTilde • Gen = R + e • P` when `R = k • Gen` and `P = d • Gen`. -/
theorem adaptor_presig_verifies (Gen P R : G) (k d e sTilde : ℤ)
    (hP : P = d • Gen) (hR : R = k • Gen) (hs : sTilde = k + e * d) :
    sTilde • Gen = R + e • P := by
  rw [hs, add_smul, mul_zsmul, hR, hP]

/-- Completed adaptor signature verification: adding the adaptor secret `t`
moves the nonce point from `R` to `R + T`. -/
theorem adaptor_completion_verifies (Gen P R T : G) (k d e t sTilde : ℤ)
    (hP : P = d • Gen) (hR : R = k • Gen) (hT : T = t • Gen)
    (hsTilde : sTilde = k + e * d) :
    (sTilde + t) • Gen = (R + T) + e • P := by
  rw [add_smul, hT, hR, hP]
  have hpre : sTilde • Gen = k • Gen + e • (d • Gen) := by
    rw [hsTilde, add_smul, mul_zsmul]
  rw [hpre]
  abel

/-- Exact adaptor secret extraction from the completed scalar. -/
theorem adaptor_extract_secret (s sTilde t : ℤ)
    (hs : s = sTilde + t) :
    s - sTilde = t := by
  linarith

/-- Group-level extraction modulo the adaptor point: if `T = t • Gen` and
`s - sTilde = t`, then `(s - sTilde) • Gen = T`. -/
theorem adaptor_extract_group (Gen T : G) (s sTilde t : ℤ)
    (hT : T = t • Gen) (hst : s - sTilde = t) :
    (s - sTilde) • Gen = T := by
  rw [hst, hT]

/-- Bob's signature completion after extracting `t` from Alice's completed
signature: given Bob's valid pre-signature and the extracted adaptor point,
`(sBTilde + t) • Gen = (RB + T) + eB • PB`. -/
theorem bob_completion_transfer (Gen PB RB T : G) (eB sBTilde t : ℤ)
    (hpreB : sBTilde • Gen = RB + eB • PB)
    (hT : T = t • Gen) :
    (sBTilde + t) • Gen = (RB + T) + eB • PB := by
  rw [add_smul, hT, hpreB]
  abel

end GroupAlgebra

section Curve

/-- secp256k1 `j = 0` curve endomorphism `(x,y) -> (β*x,y)` preservation. -/
theorem secp256k1_curve_endomorphism {F : Type*} [CommRing F] (β x y : F)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (β * x) ^ 3 + 7 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

end Curve

end AdaptorSwap
