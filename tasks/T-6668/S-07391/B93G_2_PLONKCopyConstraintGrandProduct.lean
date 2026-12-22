import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B93G_2

def flatWire {F : Type*} (n : ℕ) (a b c : ℕ → F) (p : ℕ) : F :=
  if p < n then a p else if p < 2 * n then b (p - n) else c (p - 2 * n)

/-- `PLONK` 3-Column Permutation Copy-Constraint Grand-Product Argument, Telescoping Accumulator Closure &
    `α`-Batched Master Quotient Theorem (Gabizon-Williamson-Ciobotaru, 2019). -/
theorem plonk_copy_constraint_grand_product
    {F : Type*} [CommRing F]
    (n : ℕ) (a b c id_pos : ℕ → F) (σ σ_inv : ℕ → ℕ) (β γ : F)
    (hσ : ∀ p, p < 3 * n → σ p < 3 * n)
    (hσinv : ∀ q, q < 3 * n → σ_inv q < 3 * n)
    (hinvL : ∀ p, p < 3 * n → σ_inv (σ p) = p)
    (hinvR : ∀ q, q < 3 * n → σ (σ_inv q) = q)
    (hcopy : ∀ p, p < 3 * n → flatWire n a b c (σ p) = flatWire n a b c p) :
    let num := fun i =>
      (a i + β * id_pos i + γ) * (b i + β * id_pos (n + i) + γ) * (c i + β * id_pos (2 * n + i) + γ)
    let den := fun i =>
      (a i + β * id_pos (σ i) + γ) * (b i + β * id_pos (σ (n + i)) + γ) * (c i + β * id_pos (σ (2 * n + i)) + γ)
    (∏ i ∈ Finset.range n, num i) = (∏ i ∈ Finset.range n, den i) ∧
    (∀ (Z : ℕ → F) (inv_D : F),
      Z 0 = 1 → (∀ i, i < n → Z (i + 1) * den i = Z i * num i) →
      Z n * (∏ i ∈ Finset.range n, den i) = (∏ i ∈ Finset.range n, den i) ∧
      ((∏ i ∈ Finset.range n, den i) * inv_D = 1 → Z n = 1)) ∧
    (∀ (qL qR qO qM qC ax bx cx Zcur Znext den_x num_x L1 ZH Q1 Q2 Q3 α : F),
      qL * ax + qR * bx + qO * cx + qM * ax * bx + qC = ZH * Q1 →
      Znext * den_x - Zcur * num_x = ZH * Q2 →
      L1 * (Zcur - 1) = ZH * Q3 →
      (qL * ax + qR * bx + qO * cx + qM * ax * bx + qC) +
        α * (Znext * den_x - Zcur * num_x) + α ^ 2 * (L1 * (Zcur - 1)) =
      ZH * (Q1 + α * Q2 + α ^ 2 * Q3)) := by
  intro num den
  have hsplit3 : ∀ (f : ℕ → F),
      (∏ p ∈ Finset.range (3 * n), f p) =
      ∏ i ∈ Finset.range n, (f i * f (n + i) * f (2 * n + i)) := by
    intro f
    have h3n : 3 * n = (n + n) + n := by omega
    rw [h3n, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : n + n + i = 2 * n + i := by omega
    rw [hi]
  have hnum_flat : (∏ i ∈ Finset.range n, num i) =
      ∏ p ∈ Finset.range (3 * n), (flatWire n a b c p + β * id_pos p + γ) := by
    rw [hsplit3]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    dsimp only [num, flatWire]
    have h1 : ¬(n + i < n) := by omega
    have h2 : n + i < 2 * n := by omega
    have h3 : n + i - n = i := by omega
    have h4 : ¬(2 * n + i < n) := by omega
    have h5 : ¬(2 * n + i < 2 * n) := by omega
    have h6 : 2 * n + i - 2 * n = i := by omega
    simp [hin, h1, h2, h3, h4, h5, h6]
  have hden_flat : (∏ i ∈ Finset.range n, den i) =
      ∏ p ∈ Finset.range (3 * n), (flatWire n a b c p + β * id_pos (σ p) + γ) := by
    rw [hsplit3]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    dsimp only [den, flatWire]
    have h1 : ¬(n + i < n) := by omega
    have h2 : n + i < 2 * n := by omega
    have h3 : n + i - n = i := by omega
    have h4 : ¬(2 * n + i < n) := by omega
    have h5 : ¬(2 * n + i < 2 * n) := by omega
    have h6 : 2 * n + i - 2 * n = i := by omega
    simp [hin, h1, h2, h3, h4, h5, h6]
  have hgrand : (∏ i ∈ Finset.range n, num i) = ∏ i ∈ Finset.range n, den i := by
    rw [hnum_flat, hden_flat]
    have hcopy_prod : (∏ p ∈ Finset.range (3 * n), (flatWire n a b c p + β * id_pos (σ p) + γ)) =
        ∏ p ∈ Finset.range (3 * n), (flatWire n a b c (σ p) + β * id_pos (σ p) + γ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hcopy p (Finset.mem_range.mp hp)]
    rw [hcopy_prod]
    symm
    refine Finset.prod_bij (fun p _ => σ p)
      (fun p hp => Finset.mem_range.mpr (hσ p (Finset.mem_range.mp hp)))
      (fun p hp q hq hpq => by
        have h := congrArg σ_inv hpq
        rwa [hinvL p (Finset.mem_range.mp hp), hinvL q (Finset.mem_range.mp hq)] at h)
      (fun q hq => ⟨σ_inv q, Finset.mem_range.mpr (hσinv q (Finset.mem_range.mp hq)),
        hinvR q (Finset.mem_range.mp hq)⟩)
      (fun _ _ => rfl)
  refine ⟨hgrand, ?_, ?_⟩
  · intro Z inv_D hZ0 hZrec
    have hacc : ∀ k, k ≤ n →
        Z k * (∏ i ∈ Finset.range k, den i) = ∏ i ∈ Finset.range k, num i := by
      intro k
      induction k with
      | zero => intro _; simp [hZ0]
      | succ r ih =>
        intro hr
        have hlt : r < n := Nat.lt_of_succ_le hr
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        calc Z (r + 1) * ((∏ i ∈ Finset.range r, den i) * den r)
            = (Z (r + 1) * den r) * (∏ i ∈ Finset.range r, den i) := by ring
          _ = (Z r * num r) * (∏ i ∈ Finset.range r, den i) := by rw [hZrec r hlt]
          _ = (Z r * ∏ i ∈ Finset.range r, den i) * num r := by ring
          _ = (∏ i ∈ Finset.range r, num i) * num r := by rw [ih (Nat.le_of_succ_le hr)]
    have hfin : Z n * (∏ i ∈ Finset.range n, den i) = ∏ i ∈ Finset.range n, den i := by
      rw [hacc n (le_refl n), hgrand]
    refine ⟨hfin, ?_⟩
    intro hDinv
    calc Z n = Z n * ((∏ i ∈ Finset.range n, den i) * inv_D) := by rw [hDinv, mul_one]
      _ = (Z n * ∏ i ∈ Finset.range n, den i) * inv_D := by ring
      _ = (∏ i ∈ Finset.range n, den i) * inv_D := by rw [hfin]
      _ = 1 := hDinv
  · intro qL qR qO qM qC ax bx cx Zcur Znext den_x num_x L1 ZH Q1 Q2 Q3 α hg hp hb
    rw [hg, hp, hb]
    ring

end B93G_2
