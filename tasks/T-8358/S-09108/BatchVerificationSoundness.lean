import Mathlib.Tactic

/-!
# T-8358 companion: 1/r soundness of random-linear-combination batch verification

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R368`
proving `ECDLP.R368.H2`: completeness of linear batch verification
(`r | e1 -> r | e2 -> r | (e1 + rho1*e2)`) and `1/r` soundness: if two
weights rho1, rho2 with `(rho1 - rho2)*inv ≡ 1 (mod r)` both satisfy
`r | (e1 + rho_i*e2)`, then `r | e1` and `r | e2`.
-/

namespace ECDLP.R368

/-- **T-8358 target theorem `ECDLP.R368.H2`**: linear-combination batch
verification completeness and `1/r` soundness. -/
theorem H2 {R : Type*} [CommRing R] (r e1 e2 rho1 rho2 inv : R)
    (h1 : r ∣ (e1 + rho1 * e2))
    (h2 : r ∣ (e1 + rho2 * e2))
    (hinv : r ∣ ((rho1 - rho2) * inv - 1)) :
    (r ∣ e1 → r ∣ e2 → r ∣ (e1 + rho1 * e2)) ∧
    r ∣ e1 ∧ r ∣ e2 := by
  have hcomp : r ∣ e1 → r ∣ e2 → r ∣ (e1 + rho1 * e2) := by
    intro he1 he2
    rcases he1 with ⟨a, ha⟩
    rcases he2 with ⟨b, hb⟩
    refine ⟨a + rho1 * b, ?_⟩
    rw [ha, hb]
    ring
  have hA : r ∣ ((e1 + rho1 * e2) - (e1 + rho2 * e2)) * inv -
      ((rho1 - rho2) * inv - 1) * e2 :=
    dvd_sub (dvd_mul_of_dvd_left (dvd_sub h1 h2) inv)
      (dvd_mul_of_dvd_left hinv e2)
  have hA_eq : ((e1 + rho1 * e2) - (e1 + rho2 * e2)) * inv -
      ((rho1 - rho2) * inv - 1) * e2 = e2 := by ring
  have he2 : r ∣ e2 := by
    rw [← hA_eq]
    exact hA
  have he1 : r ∣ e1 := by
    have hmul : r ∣ rho1 * e2 := by
      rcases he2 with ⟨q, hq⟩
      refine ⟨rho1 * q, ?_⟩
      rw [hq]
      ring
    have hsub : r ∣ (e1 + rho1 * e2) - rho1 * e2 := dvd_sub h1 hmul
    have heq : (e1 + rho1 * e2) - rho1 * e2 = e1 := by ring
    rwa [heq] at hsub
  exact ⟨hcomp, he1, he2⟩

/-- Completeness of random-linear-combination batch verification: if both
individual error equations vanish modulo `r`, their linear combination
vanishes modulo `r`. -/
theorem H2_complete {R : Type*} [CommRing R] (r e1 e2 rho1 : R)
    (he1 : r ∣ e1) (he2 : r ∣ e2) :
    r ∣ (e1 + rho1 * e2) := by
  rcases he1 with ⟨a, ha⟩
  rcases he2 with ⟨b, hb⟩
  refine ⟨a + rho1 * b, ?_⟩
  rw [ha, hb]
  ring

/-- Soundness consequence: from the two weighted batch equations and the
inverse condition, the individual errors are both divisible by `r`. -/
theorem H2_soundness {R : Type*} [CommRing R] (r e1 e2 rho1 rho2 inv : R)
    (h1 : r ∣ (e1 + rho1 * e2))
    (h2 : r ∣ (e1 + rho2 * e2))
    (hinv : r ∣ ((rho1 - rho2) * inv - 1)) :
    r ∣ e1 ∧ r ∣ e2 :=
  (H2 r e1 e2 rho1 rho2 inv h1 h2 hinv).2

end ECDLP.R368
