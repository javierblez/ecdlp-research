import Mathlib

/-!
# T-2448 (partial): Bulletproofs Inner-Product Argument — folding core

Over a prime field `ZMod r` and an additive `ZMod r`-module `G`:
* inner product `ip a b = Σ a_i b_i`, Pedersen-style IPA commitment;
* single-round folding `a' = x aL + x⁻¹ aR`, `b' = x⁻¹ bL + x bR`,
  `g' = x⁻¹ gL + x gR`, `h' = x hL + x⁻¹ hR`;
* exact inner-product folding identity and commitment invariant
  `ipaCommit g' h' u a' b' = ipaCommit g h u a b + x^2 • L + (x⁻¹)^2 • R`.
-/

open Finset

namespace IPA

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Inner product of two vectors over `ZMod r`. -/
def ip {n : ℕ} (a b : Fin n → ZMod r) : ZMod r := ∑ i, a i * b i

/-- Pedersen-style IPA commitment in an additive `ZMod r`-module `G`. -/
noncomputable def ipaCommit {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {n : ℕ}
    (g h : Fin n → G) (u : G) (a b : Fin n → ZMod r) : G :=
  (∑ i, a i • g i) + (∑ i, b i • h i) + ip a b • u

/-- Left half of a vector of length `2m`. -/
def halfL {α : Type*} {m : ℕ} (a : Fin (m + m) → α) : Fin m → α :=
  fun i => a (finSumFinEquiv (Sum.inl i))

/-- Right half of a vector of length `2m`. -/
def halfR {α : Type*} {m : ℕ} (a : Fin (m + m) → α) : Fin m → α :=
  fun i => a (finSumFinEquiv (Sum.inr i))

lemma sum_half {α : Type*} {m : ℕ} [AddCommMonoid α] (f : Fin (m + m) → α) :
    ∑ i : Fin (m + m), f i = (∑ i : Fin m, f (finSumFinEquiv (Sum.inl i))) +
      (∑ i : Fin m, f (finSumFinEquiv (Sum.inr i))) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]

/-- Folded `a' = x * aL + x⁻¹ * aR`. -/
def foldA {m : ℕ} (x : ZMod r) (a : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x * halfL a i + x⁻¹ * halfR a i

/-- Folded `b' = x⁻¹ * bL + x * bR`. -/
def foldB {m : ℕ} (x : ZMod r) (b : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x⁻¹ * halfL b i + x * halfR b i

/-- Folded generators `g' = x⁻¹ • gL + x • gR`. -/
noncomputable def foldG {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (g : Fin (m + m) → G) : Fin m → G :=
  fun i => x⁻¹ • halfL g i + x • halfR g i

/-- Folded generators `h' = x • hL + x⁻¹ • hR`. -/
noncomputable def foldH {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (h : Fin (m + m) → G) : Fin m → G :=
  fun i => x • halfL h i + x⁻¹ • halfR h i

/-- **Single-round IPA inner-product folding identity**:
`ip a' b' = ip a b + x^2 * ip aL bR + (x^-1)^2 * ip aR bL`. -/
theorem ip_fold {m : ℕ} (x : ZMod r) (hx : x ≠ 0) (a b : Fin (m + m) → ZMod r) :
    ip (foldA x a) (foldB x b) =
      ip a b + x ^ 2 * ip (halfL a) (halfR b) + (x⁻¹) ^ 2 * ip (halfR a) (halfL b) := by
  unfold ip
  rw [sum_half (fun i => a i * b i)]
  simp only [foldA, foldB, halfL, halfR]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- Cross-term `L` of the single-round IPA:
`L = Σ aL_i • gR_i + Σ bR_i • hL_i + ip aL bR • u`. -/
noncomputable def ipaL {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i, halfL a i • halfR g i) + (∑ i, halfR b i • halfL h i) + ip (halfL a) (halfR b) • u

/-- Cross-term `R` of the single-round IPA:
`R = Σ aR_i • gL_i + Σ bL_i • hR_i + ip aR bL • u`. -/
noncomputable def ipaR {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i, halfR a i • halfL g i) + (∑ i, halfL b i • halfR h i) + ip (halfR a) (halfL b) • u


/-- Scalar folding identity for the `a`-side: `(x a1 + x⁻¹ a2) • (x⁻¹ • g1 + x • g2)
= a1 • g1 + x^2 • (a1 • g2) + (x⁻¹)^2 • (a2 • g1) + a2 • g2`. -/
lemma fold_smul_a {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (x : ZMod r) (hx : x ≠ 0)
    (a1 a2 : ZMod r) (g1 g2 : G) :
    (x * a1 + x⁻¹ * a2) • (x⁻¹ • g1 + x • g2) =
      a1 • g1 + x ^ 2 • (a1 • g2) + (x⁻¹) ^ 2 • (a2 • g1) + a2 • g2 := by
  rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : x * a1 * x⁻¹ = a1 := by field_simp
  have h2 : x * a1 * x = x ^ 2 * a1 := by ring
  have h3 : x⁻¹ * a2 * x⁻¹ = (x⁻¹) ^ 2 * a2 := by ring
  have h4 : x⁻¹ * a2 * x = a2 := by field_simp
  rw [h1, h2, h3, h4]
  simp only [smul_smul]
  abel

/-- Scalar folding identity for the `b`-side: `(x⁻¹ b1 + x b2) • (x • h1 + x⁻¹ • h2)
= b1 • h1 + (x⁻¹)^2 • (b1 • h2) + x^2 • (b2 • h1) + b2 • h2`. -/
lemma fold_smul_b {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (x : ZMod r) (hx : x ≠ 0)
    (b1 b2 : ZMod r) (h1 h2 : G) :
    (x⁻¹ * b1 + x * b2) • (x • h1 + x⁻¹ • h2) =
      b1 • h1 + (x⁻¹) ^ 2 • (b1 • h2) + x ^ 2 • (b2 • h1) + b2 • h2 := by
  rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : x⁻¹ * b1 * x = b1 := by field_simp
  have h2 : x⁻¹ * b1 * x⁻¹ = (x⁻¹) ^ 2 * b1 := by ring
  have h3 : x * b2 * x = x ^ 2 * b2 := by ring
  have h4 : x * b2 * x⁻¹ = b2 := by field_simp
  rw [h1, h2, h3, h4]
  simp only [smul_smul]
  abel

/-- **Single-round IPA commitment invariant**:
`ipaCommit g' h' u a' b' = ipaCommit g h u a b + x^2 • L + (x⁻¹)^2 • R`. -/
theorem ipaCommit_fold {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (hx : x ≠ 0) (g h : Fin (m + m) → G) (u : G)
    (a b : Fin (m + m) → ZMod r) :
    ipaCommit (foldG x g) (foldH x h) u (foldA x a) (foldB x b) =
      ipaCommit g h u a b + x ^ 2 • ipaL g h u a b + (x⁻¹) ^ 2 • ipaR g h u a b := by
  unfold ipaCommit
  rw [ip_fold x hx a b]
  unfold foldG foldH foldA foldB ipaL ipaR
  rw [sum_half (fun i => a i • g i), sum_half (fun i => b i • h i)]
  have hA : ∑ i : Fin m, (x * halfL a i + x⁻¹ * halfR a i) • (x⁻¹ • halfL g i + x • halfR g i) =
      (∑ i, halfL a i • halfL g i) + x ^ 2 • (∑ i, halfL a i • halfR g i) +
        (x⁻¹) ^ 2 • (∑ i, halfR a i • halfL g i) + (∑ i, halfR a i • halfR g i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact fold_smul_a x hx (halfL a i) (halfR a i) (halfL g i) (halfR g i)
  have hB : ∑ i : Fin m, (x⁻¹ * halfL b i + x * halfR b i) • (x • halfL h i + x⁻¹ • halfR h i) =
      (∑ i, halfL b i • halfL h i) + (x⁻¹) ^ 2 • (∑ i, halfL b i • halfR h i) +
        x ^ 2 • (∑ i, halfR b i • halfL h i) + (∑ i, halfR b i • halfR h i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact fold_smul_b x hx (halfL b i) (halfR b i) (halfL h i) (halfR h i)
  rw [hA, hB]
  simp only [smul_add, smul_sum, Finset.smul_sum, smul_smul]
  rw [add_smul, add_smul]
  simp only [halfL, halfR]
  abel

end IPA
