import Mathlib.Tactic

/-!
# Additive Energy, Sidon Step-Set Bounds, and Cayley Operator Identities (D-09)

Genuine Lean 4 + Mathlib formalization supporting the open `D-09` spectral mixing
and Sidon step-set tracks (`T-2536`, `T-2724`):

1. `sidon_diff_count_le`: any Sidon set `A` of size `m` inside an `AddCommGroup` `G`
   with `Fintype.card G = r` has all `m * (m - 1)` nonzero ordered differences distinct,
   so `m * (m - 1) ≤ r - 1`.
2. `sidon_sumset_exact_card`: for any finite Sidon set `A` in an `AddCommGroup`,
   `2 * (sumset A).card = A.card * (A.card + 1)`.
3. `sidon_energy_exact`: defining additive energy
   `addEnergy A = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card`,
   every Sidon set `A` of size `m` satisfies `addEnergy A = 2 * m ^ 2 - m`.
4. `cauchy_schwarz_additive_energy_lb`: for any `S : Finset α` and `r : α → ℝ`
   with `∑ s ∈ S, r s = m ^ 2`, `m ^ 4 ≤ S.card * ∑ s ∈ S, (r s) ^ 2`.
5. `spectral_gap_exp_decay`: if `0 ≤ γ ≤ 1` and `|lam| ≤ 1 - γ`, then
   `|lam| ^ t ≤ Real.exp (-γ * t)`.
6. `cayley_const_eigenvector_and_bound`: for any nonempty step set `S : Finset G`,
   the Cayley random-walk operator `(cayleyOp S f) x = (1 / S.card) * ∑ s ∈ S, f (x + s)`
   satisfies `cayleyOp S (fun _ => 1) x = 1` (eigenvalue `1` with constant eigenvector)
   and `|cayleyOp S f x| ≤ B` whenever `∀ y, |f y| ≤ B` (spectral radius `≤ 1`).
-/

namespace SpectralCayleyBound

/-- A finite set `A` in an additive commutative group is **Sidon** if equal sums
`a₁ + a₂ = b₁ + b₂` with `a₁, a₂, b₁, b₂ ∈ A` come only from the same unordered pair. -/
def IsSidon {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ A, ∀ b2 ∈ A,
    a1 + a2 = b1 + b2 → (a1 = b1 ∧ a2 = b2) ∨ (a1 = b2 ∧ a2 = b1)

/-- Additive energy `E(A) = |{(a₁, a₂, b₁, b₂) ∈ A⁴ : a₁ + a₂ = b₁ + b₂}|`. -/
def addEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Sumset `A + A`. -/
def sumset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Uniform `S`-step Cayley walk operator on functions `G → ℝ`. -/
noncomputable def cayleyOp {G : Type*} [AddCommGroup G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ s ∈ S, f (x + s)

/-- Helper: diagonal cardinality `|{(a, b) ∈ A × A : a = b}| = |A|`. -/
private lemma diag_card_eq {G : Type*} [DecidableEq G] (A : Finset G) :
    ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
  have h : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun _ _ hp => (Prod.mk.inj hp).1)]

/-- Helper: off-diagonal cardinality `|{(a, b) ∈ A × A : a ≠ b}| = |A| * (|A| - 1)`. -/
private lemma off_card_eq {G : Type*} [DecidableEq G] (A : Finset G) :
    ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = A.card * (A.card - 1) := by
  have htot := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p => p.1 = p.2)
  rw [diag_card_eq, Finset.card_product] at htot
  have hm : A.card * (A.card - 1) + A.card = A.card * A.card := by
    cases hc : A.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.add_comm]
  change ((A ×ˢ A).filter (fun p => ¬ p.1 = p.2)).card = A.card * (A.card - 1)
  omega

/-- **1. Sidon distinct nonzero differences bound**: `m * (m - 1) ≤ r - 1`. -/
theorem sidon_diff_count_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hS : IsSidon A) :
    A.card * (A.card - 1) ≤ Fintype.card G - 1 := by
  set off := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hoff_card : off.card = A.card * (A.card - 1) := off_card_eq A
  have hinj : Set.InjOn (fun p : G × G => p.1 - p.2) (off : Set (G × G)) := by
    intro ⟨a1, a2⟩ h1 ⟨b1, b2⟩ h2 heq
    simp only [Finset.mem_coe, off, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsum : a1 + b2 = b1 + a2 := by
      have := congr_arg (fun z => z + a2 + b2) heq
      dsimp only at this
      calc a1 + b2 = (a1 - a2) + a2 + b2 := by abel
        _ = (b1 - b2) + a2 + b2 := this
        _ = b1 + a2 := by abel
    rcases hS a1 h1.1.1 b2 h2.1.2 b1 h2.1.1 a2 h1.1.2 hsum with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb.symm
    · exact absurd ha h1.2
  have hsub : off.image (fun p => p.1 - p.2) ⊆ Finset.univ.erase (0 : G) := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    simp only [off, Finset.mem_filter, Finset.mem_product] at hab
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hab.2, Finset.mem_univ _⟩
  calc A.card * (A.card - 1) = off.card := hoff_card.symm
    _ = (off.image (fun p => p.1 - p.2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.erase (0 : G)).card := Finset.card_le_card hsub
    _ = Fintype.card G - 1 := by simp

/-- **2. Exact Sidon sumset cardinality**: `2 * |A + A| = |A| * (|A| + 1)`. -/
theorem sidon_sumset_exact_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hS : IsSidon A) :
    2 * (sumset A).card = A.card * (A.card + 1) := by
  set diag := (A ×ˢ A).filter (fun p => p.1 = p.2)
  set off := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hdiag_card : diag.card = A.card := diag_card_eq A
  have hoff_card : off.card = A.card * (A.card - 1) := off_card_eq A
  set sd := diag.image (fun p => p.1 + p.2)
  set so := off.image (fun p => p.1 + p.2)
  have hunion : sumset A = sd ∪ so := by
    ext s; simp only [sumset, sd, so, diag, off, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = p.2
      · left; exact ⟨p, ⟨hp, h⟩, rfl⟩
      · right; exact ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro (⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  have hdisj : Disjoint sd so := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨⟨a1, a2⟩, h1, he1⟩ := Finset.mem_image.mp hs1
    obtain ⟨⟨b1, b2⟩, h2, he2⟩ := Finset.mem_image.mp hs2
    simp only [diag, off, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsum : a1 + a2 = b1 + b2 := by rw [he1, he2]
    rcases hS a1 h1.1.1 a2 h1.1.2 b1 h2.1.1 b2 h2.1.2 hsum with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h2.2 (by rw [← ha, ← hb, h1.2])
    · exact h2.2 (by rw [← hb, ← ha, h1.2])
  have hsd_card : sd.card = A.card := by
    rw [← hdiag_card]
    apply Finset.card_image_of_injOn
    intro ⟨a1, a2⟩ h1 ⟨b1, b2⟩ h2 heq
    simp only [Finset.mem_coe, diag, Finset.mem_filter, Finset.mem_product] at h1 h2
    rcases hS a1 h1.1.1 a2 h1.1.2 b1 h2.1.1 b2 h2.1.2 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact Prod.ext (by rw [ha, h2.2]) (by rw [hb, ← h2.2])
  have hso_card : 2 * so.card = off.card := by
    have hfib : ∀ s ∈ so, (off.filter (fun p => p.1 + p.2 = s)).card = 2 := by
      intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
      simp only [off, Finset.mem_filter, Finset.mem_product] at hab
      have heq : off.filter (fun p => p.1 + p.2 = a + b) = {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        simp only [off, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨hc, hd⟩, _⟩, hcd⟩
          rcases hS c hc d hd a hab.1.1 b hab.1.2 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (h | h) <;> cases h
          · exact ⟨⟨hab.1, hab.2⟩, rfl⟩
          · exact ⟨⟨⟨hab.1.2, hab.1.1⟩, hab.2.symm⟩, add_comm b a⟩
      rw [heq, Finset.card_pair (fun h => hab.2 (Prod.mk.inj h).1)]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 + p.2)
      (s := off) (t := so) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, hsd_card, hso_card, hoff_card]
  cases hc : A.card with
  | zero => simp
  | succ k => simp; ring

/-- **3. Exact Sidon additive energy**: `E(A) = 2 * |A|^2 - |A|`. -/
theorem sidon_energy_exact {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hS : IsSidon A) :
    addEnergy A = 2 * A.card ^ 2 - A.card := by
  set AA := A ×ˢ A
  have hfib : ∀ p ∈ AA, (AA.filter (fun q => p.1 + p.2 = q.1 + q.2)).card =
      if p.1 = p.2 then 1 else 2 := by
    intro ⟨a, b⟩ hab
    simp only [AA, Finset.mem_product] at hab
    split_ifs with heq
    · have hf : AA.filter (fun q => a + b = q.1 + q.2) = {(a, b)} := by
        ext ⟨c, d⟩
        simp only [AA, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hc, hd⟩, hcd⟩
          rcases hS a hab.1 b hab.2 c hc d hd hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Prod.ext heq.symm heq
        · rintro h; cases h; exact ⟨hab, rfl⟩
      rw [hf, Finset.card_singleton]
    · have hf : AA.filter (fun q => a + b = q.1 + q.2) = {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        simp only [AA, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hc, hd⟩, hcd⟩
          rcases hS a hab.1 b hab.2 c hc d hd hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (h | h) <;> cases h
          · exact ⟨hab, rfl⟩
          · exact ⟨⟨hab.2, hab.1⟩, add_comm a b⟩
      rw [hf, Finset.card_pair (fun h => heq (Prod.mk.inj h).1)]
  have hsum_card : addEnergy A = ∑ p ∈ AA, (AA.filter (fun q => p.1 + p.2 = q.1 + q.2)).card := by
    unfold addEnergy
    have hbi : (AA ×ˢ AA).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) =
        AA.biUnion (fun p => (AA.filter (fun q => p.1 + p.2 = q.1 + q.2)).image (fun q => (p, q))) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp, hq⟩, heq⟩; exact ⟨p, hp, q, ⟨hq, heq⟩, rfl⟩
      · rintro ⟨p', hp', q', ⟨hq', heq⟩, hpair⟩
        cases hpair; exact ⟨⟨hp', hq'⟩, heq⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro p1 _ p2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, he1⟩ := h1
      obtain ⟨_, _, he2⟩ := h2
      exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
  rw [hsum_card, Finset.sum_congr rfl hfib, Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [diag_card_eq A]
  change A.card + ((A ×ˢ A).filter (fun p => ¬ p.1 = p.2)).card * 2 = 2 * A.card ^ 2 - A.card
  have hnot_eq : (A ×ˢ A).filter (fun p => ¬ p.1 = p.2) = (A ×ˢ A).filter (fun p => p.1 ≠ p.2) := rfl
  rw [hnot_eq, off_card_eq A]
  cases hc : A.card with
  | zero => simp
  | succ k =>
    have : (k + 1) + (k + 1) * k * 2 = 2 * (k + 1) ^ 2 - (k + 1) := by
      have h1 : 2 * (k + 1) ^ 2 = (k + 1) + (k + 1) * k * 2 + (k + 1) := by ring
      omega
    exact this

/-- **4. Cauchy-Schwarz additive-energy lower bound**: `m^4 ≤ |S| * ∑ (r s)^2`. -/
theorem cauchy_schwarz_additive_energy_lb {α : Type*} (S : Finset α) (r : α → ℝ) (m : ℝ)
    (hsum : ∑ s ∈ S, r s = m ^ 2) :
    m ^ 4 ≤ (S.card : ℝ) * ∑ s ∈ S, (r s) ^ 2 := by
  by_cases hE : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hE
    rw [hSe, Finset.sum_empty] at hsum
    have hm4 : m ^ 4 = 0 := by nlinarith [hsum]
    simp [hE, hm4]
  · have hpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hE
    set c : ℝ := m ^ 2 / (S.card : ℝ)
    have hnn : 0 ≤ ∑ s ∈ S, (r s - c) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ s ∈ S, (r s - c) ^ 2 =
        ∑ s ∈ S, (r s) ^ 2 - 2 * c * (∑ s ∈ S, r s) + (S.card : ℝ) * c ^ 2 := by
      have : ∀ s, (r s - c) ^ 2 = (r s) ^ 2 - 2 * c * r s + c ^ 2 := fun s => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum] at hnn
    have hmul : 0 ≤ (S.card : ℝ) * (∑ s ∈ S, (r s) ^ 2 - 2 * c * m ^ 2 + (S.card : ℝ) * c ^ 2) :=
      mul_nonneg hpos.le hnn
    have hsimp : (S.card : ℝ) * (2 * c * m ^ 2 - (S.card : ℝ) * c ^ 2) = m ^ 4 := by
      simp only [c]; field_simp [hpos.ne']; ring
    linarith

/-- **5. Spectral-gap exponential mixing bound**: `|lam|^t ≤ exp(-γ * t)`. -/
theorem spectral_gap_exp_decay {lam γ : ℝ} {t : ℕ}
    (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hlam : |lam| ≤ 1 - γ) :
    |lam| ^ t ≤ Real.exp (-γ * (t : ℝ)) := by
  have h1 : |lam| ^ t ≤ (1 - γ) ^ t := pow_le_pow_left₀ (abs_nonneg lam) hlam t
  have h2 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
  have h3 : (1 - γ) ^ t ≤ (Real.exp (-γ)) ^ t := pow_le_pow_left₀ (by linarith) h2 t
  rw [← Real.exp_nat_mul] at h3
  have heq : (t : ℝ) * (-γ) = -γ * (t : ℝ) := by ring
  rw [heq] at h3
  exact le_trans h1 h3

/-- **6. Cayley operator constant eigenvector (`λ = 1`) and `L_∞` contraction (`|λ| ≤ 1`)**. -/
theorem cayley_const_eigenvector_and_bound {G : Type*} [AddCommGroup G]
    (S : Finset G) (hS : S.Nonempty) :
    (∀ x : G, cayleyOp S (fun _ => 1) x = 1) ∧
    (∀ (f : G → ℝ) (B : ℝ), (∀ y : G, |f y| ≤ B) → ∀ x : G, |cayleyOp S f x| ≤ B) := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  constructor
  · intro x
    unfold cayleyOp
    simp [hpos.ne']
  · intro f B hf x
    unfold cayleyOp
    rw [abs_mul, abs_of_pos (by positivity)]
    have hsum : |∑ s ∈ S, f (x + s)| ≤ ∑ _s ∈ S, B :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s _ => hf (x + s)))
    have hcard : ∑ _s ∈ S, B = (S.card : ℝ) * B := by simp
    rw [hcard] at hsum
    calc (1 / (S.card : ℝ)) * |∑ s ∈ S, f (x + s)|
        ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B := by field_simp [hpos.ne']

end SpectralCayleyBound
