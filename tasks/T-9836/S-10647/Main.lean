import Mathlib

namespace ECDLP.AdditiveEnergy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Sumset `S(A) = {a + b : a ∈ A, b ∈ A}`. -/
def sumset (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Representation count `r_A(s) = |{(a,b) ∈ A × A : a + b = s}|`. -/
def repCount (A : Finset G) (s : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card

/-- Additive energy `E(A) = ∑_{s ∈ S(A)} r_A(s)^2`. -/
def energy (A : Finset G) : ℕ :=
  ∑ s ∈ sumset A, (repCount A s) ^ 2

/-- Exact representation sum: `∑_{s ∈ S(A)} r_A(s) = |A|^2`. -/
theorem sum_repCount (A : Finset G) :
    ∑ s ∈ sumset A, repCount A s = A.card ^ 2 := by
  unfold sumset repCount
  rw [← Finset.card_eq_sum_card_fiberwise]
  · simp [Finset.card_product, pow_two]
  · intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- Cauchy-Schwarz additive-energy bound: `|A|^4 ≤ E(A) * |S(A)|`. -/
theorem card_pow_four_le (A : Finset G) :
    A.card ^ 4 ≤ energy A * (sumset A).card := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (sumset A)
    (fun _ => (1 : ℕ)) (fun s => repCount A s)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [sum_repCount] at hcs
  unfold energy
  calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ (sumset A).card * ∑ s ∈ sumset A, (repCount A s) ^ 2 := hcs
    _ = (∑ s ∈ sumset A, (repCount A s) ^ 2) * (sumset A).card := by ring

/-- Every representation count is at most `|A|`. -/
theorem repCount_le (A : Finset G) (s : G) :
    repCount A s ≤ A.card := by
  unfold repCount
  apply Finset.card_le_card_of_injOn (fun p : G × G => p.1)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq hpq
    have hpsum : p.1 + p.2 = s :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hqsum : q.1 + q.2 = s :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have h1 : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by
      have e1 : p.2 = s - p.1 := by
        rw [← hpsum]; abel
      have e2 : q.2 = s - q.1 := by
        rw [← hqsum]; abel
      rw [e1, e2, h1]
    exact Prod.ext h1 h2

/-- Trivial upper bound: `E(A) ≤ |A|^3`. -/
theorem energy_le (A : Finset G) :
    energy A ≤ A.card ^ 3 := by
  unfold energy
  calc ∑ s ∈ sumset A, (repCount A s) ^ 2
      ≤ ∑ s ∈ sumset A, A.card * repCount A s := by
        apply Finset.sum_le_sum
        intro s _
        have h := repCount_le A s
        calc (repCount A s) ^ 2 = repCount A s * repCount A s := by ring
          _ ≤ A.card * repCount A s :=
            Nat.mul_le_mul_right _ h
    _ = A.card * ∑ s ∈ sumset A, repCount A s := by
        rw [Finset.mul_sum]
    _ = A.card ^ 3 := by
        rw [sum_repCount]; ring

end ECDLP.AdditiveEnergy
