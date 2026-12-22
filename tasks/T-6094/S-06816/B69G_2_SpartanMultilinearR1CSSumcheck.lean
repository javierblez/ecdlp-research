import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace B69G_2

def boolToRing {F : Type*} [CommRing F] (b : Bool) : F :=
  if b then 1 else 0

def boolVec {F : Type*} [CommRing F] {n : ℕ} (e : Fin n → Bool) : Fin n → F :=
  fun i => boolToRing (e i)

def eqPoly {F : Type*} [CommRing F] {n : ℕ} (x : Fin n → F) (b : Fin n → Bool) : F :=
  ∏ i : Fin n, (x i * boolToRing (b i) + (1 - x i) * (1 - boolToRing (b i)))

def mle {F : Type*} [CommRing F] {n : ℕ}
    (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (x : Fin n → F) : F :=
  ∑ b ∈ H, f b * eqPoly x b

def spartanOuter {F : Type*} [CommRing F] {n : ℕ}
    (H : Finset (Fin n → Bool)) (Az Bz Cz : (Fin n → Bool) → F) (τ : Fin n → F) : F :=
  ∑ b ∈ H, eqPoly τ b * (Az b * Bz b - Cz b)

private theorem fin_prod_succ {F : Type*} [CommRing F] {n : ℕ} (g : Fin (n + 1) → F) :
    (∏ i : Fin (n + 1), g i) = g 0 * ∏ i : Fin n, g i.succ := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (0 : Fin (n + 1)))]
  congr 1
  symm
  refine Finset.prod_bij (fun (i : Fin n) _ => i.succ)
    (fun i _ => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
    (fun i _ j _ h => Fin.succ_injective n h)
    (fun j hj => ⟨j.pred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, Fin.succ_pred j _⟩)
    (fun _ _ => rfl)

/-- `Spartan` (Setty, CRYPTO 2020) Multilinear Lagrange-Basis Equality Polynomial, Hypercube MLE
    Reconstruction, R1CS Zero-Check Completeness/Extraction & 1-Round Sumcheck Halving Theorem. -/
theorem spartan_multilinear_r1cs_sumcheck {F : Type*} [CommRing F] :
    (∀ (n : ℕ) (e b : Fin n → Bool),
      eqPoly (F := F) (boolVec e) e = 1 ∧ (b ≠ e → eqPoly (F := F) (boolVec e) b = 0)) ∧
    (∀ (n : ℕ) (H : Finset (Fin n → Bool)) (f g : (Fin n → Bool) → F) (c1 c2 : F)
      (x : Fin n → F) (e : Fin n → Bool),
      (e ∈ H → mle H f (boolVec e) = f e) ∧
      mle H (fun b => c1 * f b + c2 * g b) x = c1 * mle H f x + c2 * mle H g x) ∧
    (∀ (n : ℕ) (H : Finset (Fin n → Bool)) (Az Bz Cz : (Fin n → Bool) → F),
      ((∀ b ∈ H, Az b * Bz b = Cz b) → ∀ τ : Fin n → F, spartanOuter H Az Bz Cz τ = 0) ∧
      (∀ e ∈ H, spartanOuter H Az Bz Cz (boolVec e) = Az e * Bz e - Cz e) ∧
      ((∀ τ : Fin n → F, spartanOuter H Az Bz Cz τ = 0) → ∀ e ∈ H, Az e * Bz e = Cz e)) ∧
    (∀ (n : ℕ) (H : Finset (Fin (n + 1) → Bool)) (Az Bz Cz : (Fin (n + 1) → Bool) → F)
      (τ : Fin (n + 1) → F),
      spartanOuter H Az Bz Cz τ =
        (1 - τ 0) * (∑ b ∈ H.filter (fun b => b 0 = false),
          eqPoly (fun i : Fin n => τ i.succ) (fun i : Fin n => b i.succ) * (Az b * Bz b - Cz b)) +
        τ 0 * (∑ b ∈ H.filter (fun b => b 0 = true),
          eqPoly (fun i : Fin n => τ i.succ) (fun i : Fin n => b i.succ) * (Az b * Bz b - Cz b))) := by
  have heq_diag : ∀ (n : ℕ) (e : Fin n → Bool), eqPoly (F := F) (boolVec e) e = 1 := by
    intro n e
    unfold eqPoly boolVec
    refine Finset.prod_eq_one ?_
    intro i _
    cases e i <;> simp [boolToRing]
  have heq_off : ∀ (n : ℕ) (e b : Fin n → Bool), b ≠ e → eqPoly (F := F) (boolVec e) b = 0 := by
    intro n e b hne
    have hex : ∃ i : Fin n, b i ≠ e i := Function.ne_iff.mp hne
    obtain ⟨i, hi⟩ := hex
    unfold eqPoly boolVec
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hbi : b i <;> cases hei : e i <;> simp [hbi, hei] at hi <;> simp [boolToRing]
  have hmle_eval : ∀ (n : ℕ) (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F)
      (e : Fin n → Bool), e ∈ H → mle H f (boolVec e) = f e := by
    intro n H f e he
    unfold mle
    rw [← Finset.add_sum_erase H (fun b => f b * eqPoly (boolVec e) b) he]
    rw [heq_diag n e, mul_one]
    have hrest : ∑ b ∈ H.erase e, f b * eqPoly (boolVec e) b = 0 := by
      refine Finset.sum_eq_zero ?_
      intro b hb
      rw [heq_off n e b (Finset.mem_erase.mp hb).1, mul_zero]
    rw [hrest, add_zero]
  have hmle_lin : ∀ (n : ℕ) (H : Finset (Fin n → Bool)) (f g : (Fin n → Bool) → F) (c1 c2 : F)
      (x : Fin n → F), mle H (fun b => c1 * f b + c2 * g b) x = c1 * mle H f x + c2 * mle H g x := by
    intro n H f g c1 c2 x
    unfold mle
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  have hsp_comp : ∀ (n : ℕ) (H : Finset (Fin n → Bool)) (Az Bz Cz : (Fin n → Bool) → F),
      (∀ b ∈ H, Az b * Bz b = Cz b) → ∀ τ : Fin n → F, spartanOuter H Az Bz Cz τ = 0 := by
    intro n H Az Bz Cz hsat τ
    unfold spartanOuter
    refine Finset.sum_eq_zero ?_
    intro b hb
    rw [hsat b hb, sub_self, mul_zero]
  have hsp_ext : ∀ (n : ℕ) (H : Finset (Fin n → Bool)) (Az Bz Cz : (Fin n → Bool) → F)
      (e : Fin n → Bool), e ∈ H → spartanOuter H Az Bz Cz (boolVec e) = Az e * Bz e - Cz e := by
    intro n H Az Bz Cz e he
    have hrew : spartanOuter H Az Bz Cz (boolVec e) = mle H (fun b => Az b * Bz b - Cz b) (boolVec e) := by
      unfold spartanOuter mle
      refine Finset.sum_congr rfl ?_
      intro b _; ring
    rw [hrew, hmle_eval n H (fun b => Az b * Bz b - Cz b) e he]
  have hsp_sound : ∀ (n : ℕ) (H : Finset (Fin n → Bool)) (Az Bz Cz : (Fin n → Bool) → F),
      (∀ τ : Fin n → F, spartanOuter H Az Bz Cz τ = 0) → ∀ e ∈ H, Az e * Bz e = Cz e := by
    intro n H Az Bz Cz h0 e he
    have h := hsp_ext n H Az Bz Cz e he
    rw [h0 (boolVec e)] at h
    exact sub_eq_zero.mp h.symm
  have hhalve : ∀ (n : ℕ) (H : Finset (Fin (n + 1) → Bool)) (Az Bz Cz : (Fin (n + 1) → Bool) → F)
      (τ : Fin (n + 1) → F),
      spartanOuter H Az Bz Cz τ =
        (1 - τ 0) * (∑ b ∈ H.filter (fun b => b 0 = false),
          eqPoly (fun i : Fin n => τ i.succ) (fun i : Fin n => b i.succ) * (Az b * Bz b - Cz b)) +
        τ 0 * (∑ b ∈ H.filter (fun b => b 0 = true),
          eqPoly (fun i : Fin n => τ i.succ) (fun i : Fin n => b i.succ) * (Az b * Bz b - Cz b)) := by
    intro n H Az Bz Cz τ
    unfold spartanOuter
    have hsplit : H = H.filter (fun b => b 0 = false) ∪ H.filter (fun b => b 0 = true) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        cases h0 : b 0
        · exact Or.inl ⟨hb, rfl⟩
        · exact Or.inr ⟨hb, rfl⟩
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    have hdisj : Disjoint (H.filter (fun b => b 0 = false)) (H.filter (fun b => b 0 = true)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have hf := (Finset.mem_filter.mp hb1).2
      have ht := (Finset.mem_filter.mp hb2).2
      rw [hf] at ht; cases ht
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro b hb
      have hb0 : b 0 = false := (Finset.mem_filter.mp hb).2
      unfold eqPoly
      rw [fin_prod_succ, hb0]
      simp only [boolToRing, Bool.false_eq_true, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl ?_
      intro b hb
      have hb0 : b 0 = true := (Finset.mem_filter.mp hb).2
      unfold eqPoly
      rw [fin_prod_succ, hb0]
      simp only [boolToRing, ↓reduceIte]
      ring
  exact ⟨fun n e b => ⟨heq_diag n e, heq_off n e b⟩,
         fun n H f g c1 c2 x e => ⟨hmle_eval n H f e, hmle_lin n H f g c1 c2 x⟩,
         fun n H Az Bz Cz => ⟨hsp_comp n H Az Bz Cz, hsp_ext n H Az Bz Cz, hsp_sound n H Az Bz Cz⟩,
         hhalve⟩

end B69G_2
