import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B86G_2

/-- Bayer-Groth Verifiable ElGamal/Pedersen Shuffle: Grand-Product Permutation Equivalence,
    Homomorphic Multi-Exponentiation Collapse & Telescoping Hadamard Product Argument (EUROCRYPT 2012). -/
theorem bayer_groth_verifiable_shuffle_and_product_argument
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (N : ℕ) (π π_inv : ℕ → ℕ) (a b : ℕ → F) (x y z : F),
      (∀ i, i < N → π i < N) → (∀ j, j < N → π_inv j < N) →
      (∀ i, i < N → π_inv (π i) = i) → (∀ j, j < N → π (π_inv j) = j) →
      (∀ i, i < N → b i = a (π i)) →
      (∏ i ∈ Finset.range N, (x ^ (π i) + y * b i - z)) =
      ∏ j ∈ Finset.range N, (x ^ j + y * a j - z)) ∧
    (∀ (N : ℕ) (π π_inv : ℕ → ℕ) (u v : ℕ → Gp) (r : ℕ → F) (G Y : Gp) (x : F),
      (∀ i, i < N → π i < N) → (∀ j, j < N → π_inv j < N) →
      (∀ i, i < N → π_inv (π i) = i) → (∀ j, j < N → π (π_inv j) = j) →
      let u' := fun i => u (π i) + smul (r i) G
      let v' := fun i => v (π i) + smul (r i) Y
      (∑ i ∈ Finset.range N, smul (x ^ (π i)) (u' i)) =
        (∑ j ∈ Finset.range N, smul (x ^ j) (u j)) +
        smul (∑ i ∈ Finset.range N, x ^ (π i) * r i) G ∧
      (∑ i ∈ Finset.range N, smul (x ^ (π i)) (v' i)) =
        (∑ j ∈ Finset.range N, smul (x ^ j) (v j)) +
        smul (∑ i ∈ Finset.range N, x ^ (π i) * r i) Y) ∧
    (∀ (N : ℕ) (d b : ℕ → F) (w rho_b rho_d : F) (G_vec : ℕ → Gp) (H : Gp),
      b 0 = 1 → (∀ k, k < N → b (k + 1) = b k * d k) →
      let C_b := (∑ k ∈ Finset.range N, smul (b (k + 1)) (G_vec k)) + smul rho_b H
      let C_d := (∑ k ∈ Finset.range N, smul (b k * d k) (G_vec k)) + smul rho_d H
      b N = (∏ k ∈ Finset.range N, d k) ∧
      (∑ k ∈ Finset.range N, w ^ k * (b (k + 1) - b k * d k)) = 0 ∧
      C_b - C_d = smul (rho_b - rho_d) H) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (c : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (c i) P) = smul (∑ i ∈ Finset.range M, c i) P := by
    intro M c P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  refine ⟨?_, ?_, ?_⟩
  · intro N π π_inv a b x y z hπ hπinv hinvL hinvR hb
    have hrew : (∏ i ∈ Finset.range N, (x ^ (π i) + y * b i - z)) =
        ∏ i ∈ Finset.range N, (x ^ (π i) + y * a (π i) - z) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hb i (Finset.mem_range.mp hi)]
    rw [hrew]
    refine Finset.prod_bij (fun i _ => π i)
      (fun i hi => Finset.mem_range.mpr (hπ i (Finset.mem_range.mp hi)))
      (fun i hi j hj hij => by
        have h := congrArg π_inv hij
        rwa [hinvL i (Finset.mem_range.mp hi), hinvL j (Finset.mem_range.mp hj)] at h)
      (fun j hj => ⟨π_inv j, Finset.mem_range.mpr (hπinv j (Finset.mem_range.mp hj)),
        hinvR j (Finset.mem_range.mp hj)⟩)
      (fun _ _ => rfl)
  · intro N π π_inv u v r G Y x hπ hπinv hinvL hinvR u' v'
    have hcollapse : ∀ (c : ℕ → Gp) (Base : Gp),
        (∑ i ∈ Finset.range N, smul (x ^ (π i)) (c (π i) + smul (r i) Base)) =
        (∑ j ∈ Finset.range N, smul (x ^ j) (c j)) +
        smul (∑ i ∈ Finset.range N, x ^ (π i) * r i) Base := by
      intro c Base
      have hsplit : (∑ i ∈ Finset.range N, smul (x ^ (π i)) (c (π i) + smul (r i) Base)) =
          (∑ i ∈ Finset.range N, smul (x ^ (π i)) (c (π i))) +
          (∑ i ∈ Finset.range N, smul (x ^ (π i) * r i) Base) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [haddR, ← hmul]
      rw [hsplit, hsumL]
      congr 1
      refine Finset.sum_bij (fun i _ => π i)
        (fun i hi => Finset.mem_range.mpr (hπ i (Finset.mem_range.mp hi)))
        (fun i hi j hj hij => by
          have h := congrArg π_inv hij
          rwa [hinvL i (Finset.mem_range.mp hi), hinvL j (Finset.mem_range.mp hj)] at h)
        (fun j hj => ⟨π_inv j, Finset.mem_range.mpr (hπinv j (Finset.mem_range.mp hj)),
          hinvR j (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    exact ⟨hcollapse u G, hcollapse v Y⟩
  · intro N d b w rho_b rho_d G_vec H hb0 hrec C_b C_d
    have hprod : ∀ n, n ≤ N → b n = ∏ k ∈ Finset.range n, d k := by
      intro n
      induction n with
      | zero => intro _; simp [hb0]
      | succ k ih =>
        intro hk
        rw [hrec k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), Finset.prod_range_succ]
    refine ⟨hprod N (le_refl N), ?_, ?_⟩
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [hrec k (Finset.mem_range.mp hk), sub_self, mul_zero]
    · dsimp only [C_b, C_d]
      have hsum_eq : (∑ k ∈ Finset.range N, smul (b (k + 1)) (G_vec k)) =
          ∑ k ∈ Finset.range N, smul (b k * d k) (G_vec k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hrec k (Finset.mem_range.mp hk)]
      rw [hsum_eq, hsubL]
      abel

end B86G_2
