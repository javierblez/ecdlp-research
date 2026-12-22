import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B88G_2

/-- `Plookup` Sorted-Multiset Difference Grand-Product Lookup & Telescoping Accumulator Closure Theorem
    (Gabizon-Williamson, 2020). -/
theorem plookup_sorted_multiset_grand_product
    {F : Type*} [CommRing F]
    (n d : ℕ) (f t s : ℕ → F) (σ σ_inv : ℕ → ℕ) (β γ : F)
    (hσ : ∀ k, k < n + d → σ k < n + d)
    (hσinv : ∀ m, m < n + d → σ_inv m < n + d)
    (hinvL : ∀ k, k < n + d → σ_inv (σ k) = k)
    (hinvR : ∀ m, m < n + d → σ (σ_inv m) = m)
    (hdup : ∀ i, i < n → s (σ i) = f i ∧ s (σ i + 1) = f i)
    (htrans : ∀ j, j < d → s (σ (n + j)) = t j ∧ s (σ (n + j) + 1) = t (j + 1)) :
    let s_pair := fun m => γ * (1 + β) + s m + β * s (m + 1)
    let t_pair := fun j => γ * (1 + β) + t j + β * t (j + 1)
    let num := fun k => if k < n then (1 + β) * (γ + f k) else t_pair (k - n)
    (∀ v : F, γ * (1 + β) + v + β * v = (1 + β) * (γ + v)) ∧
    (∏ m ∈ Finset.range (n + d), s_pair m) =
      (1 + β) ^ n * (∏ i ∈ Finset.range n, (γ + f i)) * (∏ j ∈ Finset.range d, t_pair j) ∧
    (∀ (Z : ℕ → F) (inv_S : F),
      Z 0 = 1 →
      (∀ k, k < n + d → Z (k + 1) * s_pair (σ k) = Z k * num k) →
      Z (n + d) * (∏ m ∈ Finset.range (n + d), s_pair m) = (∏ m ∈ Finset.range (n + d), s_pair m) ∧
      ((∏ m ∈ Finset.range (n + d), s_pair m) * inv_S = 1 → Z (n + d) = 1)) := by
  intro s_pair t_pair num
  have hcol : ∀ v : F, γ * (1 + β) + v + β * v = (1 + β) * (γ + v) := fun v => by ring
  have hbij : (∏ k ∈ Finset.range (n + d), s_pair (σ k)) = ∏ m ∈ Finset.range (n + d), s_pair m := by
    refine Finset.prod_bij (fun k _ => σ k)
      (fun k hk => Finset.mem_range.mpr (hσ k (Finset.mem_range.mp hk)))
      (fun a ha b hb hab => by
        have h := congrArg σ_inv hab
        rwa [hinvL a (Finset.mem_range.mp ha), hinvL b (Finset.mem_range.mp hb)] at h)
      (fun m hm => ⟨σ_inv m, Finset.mem_range.mpr (hσinv m (Finset.mem_range.mp hm)),
        hinvR m (Finset.mem_range.mp hm)⟩)
      (fun _ _ => rfl)
  have hpt : ∀ k, k < n + d → s_pair (σ k) = num k := by
    intro k hk
    dsimp only [s_pair, num]
    split_ifs with hkn
    · obtain ⟨h1, h2⟩ := hdup k hkn
      rw [h1, h2]; ring
    · have hj : k - n < d := by omega
      have hkn_eq : n + (k - n) = k := by omega
      obtain ⟨h1, h2⟩ := htrans (k - n) hj
      rw [hkn_eq] at h1 h2
      dsimp only [t_pair]
      rw [h1, h2]
  have hgrand : (∏ m ∈ Finset.range (n + d), s_pair m) =
      (1 + β) ^ n * (∏ i ∈ Finset.range n, (γ + f i)) * (∏ j ∈ Finset.range d, t_pair j) := by
    rw [← hbij, Finset.prod_range_add]
    have hleft : (∏ i ∈ Finset.range n, s_pair (σ i)) =
        (1 + β) ^ n * ∏ i ∈ Finset.range n, (γ + f i) := by
      have h1 : (∏ i ∈ Finset.range n, s_pair (σ i)) =
          ∏ i ∈ Finset.range n, ((1 + β) * (γ + f i)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨ha, hb⟩ := hdup i (Finset.mem_range.mp hi)
        dsimp only [s_pair]; rw [ha, hb]; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hright : (∏ j ∈ Finset.range d, s_pair (σ (n + j))) = ∏ j ∈ Finset.range d, t_pair j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨ha, hb⟩ := htrans j (Finset.mem_range.mp hj)
      dsimp only [s_pair, t_pair]; rw [ha, hb]
    rw [hleft, hright]
  refine ⟨hcol, hgrand, ?_⟩
  intro Z inv_S hZ0 hZrec
  have hacc : ∀ k, k ≤ n + d →
      Z k * (∏ i ∈ Finset.range k, s_pair (σ i)) = ∏ i ∈ Finset.range k, num i := by
    intro k
    induction k with
    | zero => intro _; simp [hZ0]
    | succ r ih =>
      intro hr
      have hlt : r < n + d := Nat.lt_of_succ_le hr
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc Z (r + 1) * ((∏ i ∈ Finset.range r, s_pair (σ i)) * s_pair (σ r))
          = (Z (r + 1) * s_pair (σ r)) * (∏ i ∈ Finset.range r, s_pair (σ i)) := by ring
        _ = (Z r * num r) * (∏ i ∈ Finset.range r, s_pair (σ i)) := by rw [hZrec r hlt]
        _ = (Z r * ∏ i ∈ Finset.range r, s_pair (σ i)) * num r := by ring
        _ = (∏ i ∈ Finset.range r, num i) * num r := by rw [ih (Nat.le_of_succ_le hr)]
  have hnum_eq : (∏ i ∈ Finset.range (n + d), num i) = ∏ i ∈ Finset.range (n + d), s_pair (σ i) := by
    refine Finset.prod_congr rfl fun i hi => (hpt i (Finset.mem_range.mp hi)).symm
  have hfin : Z (n + d) * (∏ m ∈ Finset.range (n + d), s_pair m) =
      ∏ m ∈ Finset.range (n + d), s_pair m := by
    rw [← hbij, hacc (n + d) (le_refl (n + d)), hnum_eq]
  refine ⟨hfin, ?_⟩
  intro hSinv
  calc Z (n + d) = Z (n + d) * ((∏ m ∈ Finset.range (n + d), s_pair m) * inv_S) := by rw [hSinv, mul_one]
    _ = (Z (n + d) * ∏ m ∈ Finset.range (n + d), s_pair m) * inv_S := by ring
    _ = (∏ m ∈ Finset.range (n + d), s_pair m) * inv_S := by rw [hfin]
    _ = 1 := hSinv

end B88G_2
