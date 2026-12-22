import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B61G_1

open Finset

/-- `Plookup` (Gabizon-Williamson 2020) Sorted-Multiset Difference-Pair Grand-Product Identity
    over ANY `CommRing R` & 2-Challenge `β`-Soundness over ANY `Field F`. -/
theorem plookup_grand_product_identity
    {ιS ιF ιT R F : Type*} [DecidableEq ιS] [CommRing R] [Field F]
    (I_rep I_tr : Finset ιS) (hdisj : Disjoint I_rep I_tr)
    (I_f : Finset ιF) (I_t : Finset ιT)
    (σ_f : ιS → ιF) (hσf_mem : ∀ k ∈ I_rep, σ_f k ∈ I_f)
    (hσf_inj : ∀ k1 ∈ I_rep, ∀ k2 ∈ I_rep, σ_f k1 = σ_f k2 → k1 = k2)
    (hσf_surj : ∀ j ∈ I_f, ∃ k ∈ I_rep, σ_f k = j)
    (σ_t : ιS → ιT) (hσt_mem : ∀ k ∈ I_tr, σ_t k ∈ I_t)
    (hσt_inj : ∀ k1 ∈ I_tr, ∀ k2 ∈ I_tr, σ_t k1 = σ_t k2 → k1 = k2)
    (hσt_surj : ∀ i ∈ I_t, ∃ k ∈ I_tr, σ_t k = i)
    (s_lo s_hi : ιS → R) (f : ιF → R) (t_lo t_hi : ιT → R)
    (hrep : ∀ k ∈ I_rep, s_lo k = f (σ_f k) ∧ s_hi k = f (σ_f k))
    (htr : ∀ k ∈ I_tr, s_lo k = t_lo (σ_t k) ∧ s_hi k = t_hi (σ_t k)) :
    (∀ γ β v : R, γ * (1 + β) + v + β * v = (1 + β) * (γ + v)) ∧
    (∀ γ β : R,
      ∏ k ∈ I_rep ∪ I_tr, (γ * (1 + β) + s_lo k + β * s_hi k) =
        (1 + β) ^ I_f.card * (∏ j ∈ I_f, (γ + f j)) *
        (∏ i ∈ I_t, (γ * (1 + β) + t_lo i + β * t_hi i))) ∧
    (∀ γ β1 β2 a b t1 t2 : F, β1 ≠ β2 →
      γ * (1 + β1) + a + β1 * b = γ * (1 + β1) + t1 + β1 * t2 →
      γ * (1 + β2) + a + β2 * b = γ * (1 + β2) + t1 + β2 * t2 →
      a = t1 ∧ b = t2) := by
  refine ⟨fun γ β v => by ring, ?_, ?_⟩
  · intro γ β
    rw [prod_union hdisj]
    have hcard : I_rep.card = I_f.card :=
      card_bij (fun k _ => σ_f k) hσf_mem hσf_inj (fun j hj => by obtain ⟨k, hk, h⟩ := hσf_surj j hj; exact ⟨k, hk, h⟩)
    have h1 : ∏ k ∈ I_rep, (γ * (1 + β) + s_lo k + β * s_hi k) =
        (1 + β) ^ I_f.card * ∏ j ∈ I_f, (γ + f j) := by
      have ha : ∏ k ∈ I_rep, (γ * (1 + β) + s_lo k + β * s_hi k) =
          ∏ k ∈ I_rep, ((1 + β) * (γ + f (σ_f k))) := by
        refine prod_congr rfl fun k hk => ?_
        obtain ⟨hlo, hhi⟩ := hrep k hk
        rw [hlo, hhi]; ring
      rw [ha, prod_mul_distrib, prod_const, hcard]
      congr 1
      exact prod_bij (fun k _ => σ_f k) hσf_mem hσf_inj
        (fun j hj => by obtain ⟨k, hk, h⟩ := hσf_surj j hj; exact ⟨k, hk, h⟩) (fun _ _ => rfl)
    have h2 : ∏ k ∈ I_tr, (γ * (1 + β) + s_lo k + β * s_hi k) =
        ∏ i ∈ I_t, (γ * (1 + β) + t_lo i + β * t_hi i) := by
      refine prod_bij (fun k _ => σ_t k) hσt_mem hσt_inj
        (fun i hi => by obtain ⟨k, hk, h⟩ := hσt_surj i hi; exact ⟨k, hk, h⟩) fun k hk => ?_
      obtain ⟨hlo, hhi⟩ := htr k hk
      rw [hlo, hhi]
    rw [h1, h2]
  · intro γ β1 β2 a b t1 t2 hne e1 e2
    have hdiff : (β1 - β2) * (b - t2) = 0 := by
      calc (β1 - β2) * (b - t2)
          = ((γ * (1 + β1) + a + β1 * b) - (γ * (1 + β1) + t1 + β1 * t2)) -
            ((γ * (1 + β2) + a + β2 * b) - (γ * (1 + β2) + t1 + β2 * t2)) := by ring
        _ = 0 := by rw [e1, e2, sub_self, sub_self, sub_self]
    have hb : b = t2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
    have ha : a = t1 := by
      have h0 : a - t1 = (γ * (1 + β1) + a + β1 * b) - (γ * (1 + β1) + t1 + β1 * t2) - β1 * (b - t2) := by ring
      rw [e1, hb, sub_self, sub_self, mul_zero, sub_zero] at h0
      exact sub_eq_zero.mp h0
    exact ⟨ha, hb⟩

end B61G_1
