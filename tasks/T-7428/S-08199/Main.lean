import Mathlib

/-!
# T-7428: Barreto-Naehrig (j = 0) family, formal ECDLP.R353J0.H1

For the BN family with parameter u:

* p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1   (field characteristic)
* t(u) = 6u^2 + 1                          (trace of Frobenius)
* v(u) = 6u^2 + 4u + 1                     (CM imaginary part, 4p = t^2 + 3v^2)
* r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1    (subgroup order, Phi_12-like)

We prove, for every integer u:

* `bn_order_relation` : p(u) + 1 - t(u) = r(u)
* `bn_cm_norm`        : 4 p(u) = t(u)^2 + 3 v(u)^2
* `bn_phi12_dvd`      : r(u) | (p(u)^4 - p(u)^2 + 1) = Phi_12(p(u))
* `H1`, `main`        : the conjunction of all three.

All proofs are complete term/tactic proofs over `Int` with `ring`;
no `sorry`, no `axiom`, no additional hypotheses.

Key algebra: writing s = 6u^2 so that p = r + s,

  (r+s)^4 - (r+s)^2 + 1 = r*(r^3 + 4r^2 s + 6 r s^2 + 4 s^3 - r - 2s) + (s^4 - s^2 + 1),

and s^4 - s^2 + 1 = 1296u^8 - 36u^4 + 1 = r(u) * q4(u) with q4(u) = r(-u).
-/

namespace ECDLP.R353J0

/-- BN characteristic polynomial p(u). -/
def bnP (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN trace polynomial t(u). -/
def bnT (u : ℤ) : ℤ := 6 * u ^ 2 + 1

/-- BN CM imaginary part polynomial v(u). -/
def bnV (u : ℤ) : ℤ := 6 * u ^ 2 + 4 * u + 1

/-- BN subgroup order polynomial r(u). -/
def bnR (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Explicit quotient with r(u) * q4(u) = 1296u^8 - 36u^4 + 1 = Phi_12(6u^2). -/
def q4 (u : ℤ) : ℤ := 36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1

/-- BN group order relation: #E(F_p) = p(u) + 1 - t(u) = r(u). -/
theorem bn_order_relation (u : ℤ) : bnP u + 1 - bnT u = bnR u := by
  simp only [bnP, bnT, bnR]
  ring

/-- BN CM norm equation: 4 p(u) = t(u)^2 + 3 v(u)^2 (discriminant -3 CM, j = 0). -/
theorem bn_cm_norm (u : ℤ) : 4 * bnP u = (bnT u) ^ 2 + 3 * (bnV u) ^ 2 := by
  simp only [bnP, bnT, bnV]
  ring

/-- p(u) - r(u) = 6u^2. -/
theorem bnP_eq (u : ℤ) : bnP u = bnR u + 6 * u ^ 2 := by
  simp only [bnP, bnR]
  ring

/-- Phi_12 evaluated on s = 6u^2 is an explicit multiple of r(u). -/
theorem bn_phi12_six (u : ℤ) : 1296 * u ^ 8 - 36 * u ^ 4 + 1 = bnR u * q4 u := by
  simp only [bnR, q4]
  ring

/-- The embedding-degree divisibility: r(u) | Phi_12(p(u)) = p(u)^4 - p(u)^2 + 1,
with fully explicit integer quotient. -/
theorem bn_phi12_dvd (u : ℤ) : bnR u ∣ (bnP u) ^ 4 - (bnP u) ^ 2 + 1 := by
  have h1 : (bnP u) ^ 4 - (bnP u) ^ 2 + 1
      = bnR u * ((bnR u) ^ 3 + 4 * (bnR u) ^ 2 * (6 * u ^ 2)
          + 6 * bnR u * (6 * u ^ 2) ^ 2 + 4 * (6 * u ^ 2) ^ 3
          - bnR u - 2 * (6 * u ^ 2))
        + (1296 * u ^ 8 - 36 * u ^ 4 + 1) := by
    rw [bnP_eq]
    ring
  rw [h1, bn_phi12_six]
  exact ⟨(bnR u) ^ 3 + 4 * (bnR u) ^ 2 * (6 * u ^ 2) + 6 * bnR u * (6 * u ^ 2) ^ 2
      + 4 * (6 * u ^ 2) ^ 3 - bnR u - 2 * (6 * u ^ 2) + q4 u, by ring⟩

/-- Packaged hypothesis H1: order relation, CM norm, and Phi_12 divisibility. -/
theorem H1 (u : ℤ) :
    bnP u + 1 - bnT u = bnR u
    ∧ 4 * bnP u = (bnT u) ^ 2 + 3 * (bnV u) ^ 2
    ∧ bnR u ∣ (bnP u) ^ 4 - (bnP u) ^ 2 + 1 :=
  ⟨bn_order_relation u, bn_cm_norm u, bn_phi12_dvd u⟩

/-- Main theorem (repackages H1). -/
theorem main (u : ℤ) :
    bnP u + 1 - bnT u = bnR u
    ∧ 4 * bnP u = (bnT u) ^ 2 + 3 * (bnV u) ^ 2
    ∧ bnR u ∣ (bnP u) ^ 4 - (bnP u) ^ 2 + 1 :=
  H1 u

end ECDLP.R353J0
