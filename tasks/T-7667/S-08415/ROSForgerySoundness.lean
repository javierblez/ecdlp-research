import Mathlib

namespace ROSForgerySoundness

/-- ECDLP.R978.H1: linear-combination soundness of concurrent ROS blind-Schnorr
transcripts in any ZMod r-module. -/
theorem ros_linear_combination_soundness
    {r : ℕ} [hr : Fact (Nat.Prime r)]
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (ell : ℕ) (P Q : G) (R : Fin ell → G)
    (c0 c1 : Fin ell → ZMod r) (b : Fin ell → Bool)
    (s : Fin ell → ZMod r) (cStar : ZMod r)
    (hdiff : ∀ i, c1 i - c0 i ≠ 0)
    (htrans : ∀ i, s i • P = R i + (if b i then c1 i else c0 i) • Q)
    (hbits : ∑ i : Fin ell,
        (if b i then (2 : ZMod r) ^ (i : ℕ) else 0) =
      cStar - ∑ i : Fin ell, ((c1 i - c0 i)⁻¹ * (2 : ZMod r) ^ (i : ℕ)) * c0 i) :
    let rho : Fin ell → ZMod r := fun i => (c1 i - c0 i)⁻¹ * (2 : ZMod r) ^ (i : ℕ)
    let sStar : ZMod r := ∑ i : Fin ell, rho i * s i
    sStar • P = (∑ i : Fin ell, rho i • R i) + cStar • Q := by
  intro rho sStar
  have hrho : ∀ i, rho i * (c1 i - c0 i) = (2 : ZMod r) ^ (i : ℕ) := by
    intro i
    dsimp only [rho]
    calc ((c1 i - c0 i)⁻¹ * (2 : ZMod r) ^ (i : ℕ)) * (c1 i - c0 i)
        = (2 : ZMod r) ^ (i : ℕ) * ((c1 i - c0 i)⁻¹ * (c1 i - c0 i)) := by ring
      _ = (2 : ZMod r) ^ (i : ℕ) := by rw [inv_mul_cancel₀ (hdiff i), mul_one]
  have hterm : ∀ i : Fin ell,
      rho i * (if b i then c1 i else c0 i) =
        rho i * c0 i + (if b i then (2 : ZMod r) ^ (i : ℕ) else 0) := by
    intro i
    cases hb : b i
    · simp
    · simp only [ite_true]
      calc rho i * c1 i = rho i * (c0 i + (c1 i - c0 i)) := by ring
        _ = rho i * c0 i + rho i * (c1 i - c0 i) := by ring
        _ = rho i * c0 i + (2 : ZMod r) ^ (i : ℕ) := by rw [hrho i]
  have hsumRhoC : ∑ i : Fin ell, rho i * (if b i then c1 i else c0 i) = cStar := by
    calc ∑ i : Fin ell, rho i * (if b i then c1 i else c0 i)
        = ∑ i : Fin ell, (rho i * c0 i +
            (if b i then (2 : ZMod r) ^ (i : ℕ) else 0)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin ell, rho i * c0 i) +
            ∑ i : Fin ell, (if b i then (2 : ZMod r) ^ (i : ℕ) else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin ell, rho i * c0 i) +
            (cStar - ∑ i : Fin ell, rho i * c0 i) := by rw [hbits]
      _ = cStar := by ring
  calc sStar • P
      = (∑ i : Fin ell, rho i * s i) • P := rfl
    _ = ∑ i : Fin ell, (rho i * s i) • P := by rw [Finset.sum_smul]
    _ = ∑ i : Fin ell, rho i • (s i • P) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_smul]
    _ = ∑ i : Fin ell, rho i • (R i + (if b i then c1 i else c0 i) • Q) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [htrans i]
    _ = ∑ i : Fin ell, (rho i • R i +
          rho i • ((if b i then c1 i else c0 i) • Q)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_add]
    _ = (∑ i : Fin ell, rho i • R i) +
          ∑ i : Fin ell, rho i • ((if b i then c1 i else c0 i) • Q) := by
        rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin ell, rho i • R i) +
          ∑ i : Fin ell, (rho i * (if b i then c1 i else c0 i)) • Q := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
    _ = (∑ i : Fin ell, rho i • R i) +
          (∑ i : Fin ell, rho i * (if b i then c1 i else c0 i)) • Q := by
        rw [Finset.sum_smul]
    _ = (∑ i : Fin ell, rho i • R i) + cStar • Q := by rw [hsumRhoC]

end ROSForgerySoundness
