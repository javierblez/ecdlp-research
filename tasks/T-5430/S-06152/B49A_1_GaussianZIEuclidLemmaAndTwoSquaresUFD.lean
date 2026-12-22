import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B49A_1

def gAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def gSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def gMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2
def gDvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = gMul d q
def gUnit (u : ℤ × ℤ) : Prop := ∃ v : ℤ × ℤ, gMul u v = (1, 0)
def gAssoc (α β : ℤ × ℤ) : Prop := ∃ u : ℤ × ℤ, gUnit u ∧ β = gMul u α
def gIrred (π : ℤ × ℤ) : Prop :=
  π ≠ (0, 0) ∧ ¬gUnit π ∧ ∀ a b : ℤ × ℤ, π = gMul a b → gUnit a ∨ gUnit b

private theorem gNorm_mul (z w : ℤ × ℤ) : gNorm (gMul z w) = gNorm z * gNorm w := by
  unfold gNorm gMul; ring

private theorem gNorm_nonneg (z : ℤ × ℤ) : 0 ≤ gNorm z := by
  unfold gNorm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem gNorm_eq_zero_iff (z : ℤ × ℤ) : gNorm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold gNorm; dsimp only
  constructor
  · intro h; exact Prod.ext (by nlinarith [sq_nonneg a, sq_nonneg b]) (by nlinarith [sq_nonneg a, sq_nonneg b])
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem gUnit_iff_norm_one (u : ℤ × ℤ) : gUnit u ↔ gNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hm : gNorm u * gNorm v = 1 := by rw [← gNorm_mul, hv]; unfold gNorm; ring
    have hu := gNorm_nonneg u; have hv' := gNorm_nonneg v
    have hvpos : 1 ≤ gNorm v := by
      by_contra hlt; have hv0 : gNorm v = 0 := by omega
      rw [hv0, mul_zero] at hm; omega
    nlinarith
  · intro h
    refine ⟨gConj u, ?_⟩
    unfold gMul gConj; apply Prod.ext
    · dsimp only
      have : u.1 * u.1 - u.2 * -u.2 = gNorm u := by unfold gNorm; ring
      rw [this, h]
    · dsimp only; ring

private theorem gEuclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = gAdd (gMul q β) r ∧ gNorm r < gNorm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := gNorm (c, d)
  have hNpos : 0 < N := by
    have hge := gNorm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((gNorm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + b * d; set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N); set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2); set r : ℤ × ℤ := gSub (a, b) (gMul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hu : -N ≤ 2 * (x - N * q1) ∧ 2 * (x - N * q1) ≤ N := by
    have hdiv : 2 * x + N = (2 * N) * q1 + (2 * x + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * x + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * x + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hv : -N ≤ 2 * (y - N * q2) ∧ 2 * (y - N * q2) ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  set u := x - N * q1; set v := y - N * q2
  have hnrN : gNorm r * N = gNorm (u, v) := by
    unfold r gSub gMul gNorm; dsimp only [u, v, x, y, q, N, gNorm]; ring
  have h4uv : 4 * gNorm (u, v) ≤ 2 * N ^ 2 := by
    unfold gNorm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h4 : 4 * (u ^ 2 + v ^ 2) = (2 * u) ^ 2 + (2 * v) ^ 2 := by ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r gAdd gSub; dsimp only; apply Prod.ext <;> ring

private theorem gBezout (α β : ℤ × ℤ) :
    ∃ d u v : ℤ × ℤ, gDvd d α ∧ gDvd d β ∧ gAdd (gMul u α) (gMul v β) = d := by
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (gNorm β).toNat = n →
      ∃ d u v : ℤ × ℤ, gDvd d α ∧ gDvd d β ∧ gAdd (gMul u α) (gMul v β) = d := by
    intro n; refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold gMul; apply Prod.ext <;> ring
      · unfold gMul; apply Prod.ext <;> ring
      · unfold gAdd gMul; apply Prod.ext <;> ring
    · rcases gEuclid α β hβ0 with ⟨q, r, hα_eq, hr_lt⟩
      have hβ_nn := gNorm_nonneg β; have hr_nn := gNorm_nonneg r
      rcases ih (gNorm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : gDvd d α := by
        rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨gAdd (gMul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold gAdd gMul; apply Prod.ext <;> ring
      refine ⟨d, v1, gSub u1 (gMul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]; unfold gAdd gSub gMul; apply Prod.ext <;> ring
  exact hmain (gNorm β).toNat α β rfl

private theorem gEuclid_lemma {π α β : ℤ × ℤ} (hirr : gIrred π) (hdvd : gDvd π (gMul α β)) :
    gDvd π α ∨ gDvd π β := by
  rcases gBezout π α with ⟨d, u, v, ⟨q, hπ⟩, ⟨k, hα⟩, hbez⟩
  rcases hirr.2.2 d q hπ with hdu | hqu
  · right
    rcases hdu with ⟨d', hd'⟩; rcases hdvd with ⟨m, hm⟩
    refine ⟨gAdd (gMul (gMul d' u) β) (gMul (gMul d' v) m), ?_⟩
    have h1 : gMul d' (gAdd (gMul u π) (gMul v α)) = (1, 0) := by
      rw [hbez]
      calc gMul d' d = gMul d d' := by unfold gMul; apply Prod.ext <;> ring
        _ = (1, 0) := hd'
    have hβ_eq : β = gMul (gMul d' (gAdd (gMul u π) (gMul v α))) β := by
      rw [h1]; unfold gMul; apply Prod.ext <;> ring
    nth_rw 1 [hβ_eq]
    have hstep : gMul (gMul d' (gAdd (gMul u π) (gMul v α))) β =
        gAdd (gMul π (gMul (gMul d' u) β)) (gMul (gMul d' v) (gMul α β)) := by
      unfold gAdd gMul; apply Prod.ext <;> ring
    rw [hstep, hm]; unfold gAdd gMul; apply Prod.ext <;> ring
  · left
    rcases hqu with ⟨q', hq'⟩
    refine ⟨gMul q' k, ?_⟩
    rw [hα, hπ]
    have hstep : gMul (gMul d q) (gMul q' k) = gMul (gMul d (gMul q q')) k := by
      unfold gMul; apply Prod.ext <;> ring
    rw [hstep, hq']; unfold gMul; apply Prod.ext <;> ring

private theorem gPrime_norm_irred {p : ℕ} (hp : Nat.Prime p) {π : ℤ × ℤ} (hN : gNorm π = p) :
    gIrred π := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [h0] at hN; unfold gNorm at hN; dsimp only at hN; omega
  · intro hu; rw [gUnit_iff_norm_one, hN] at hu; omega
  · intro a b hab
    have hm : (p : ℤ) = gNorm a * gNorm b := by rw [← hN, hab, gNorm_mul]
    have ha := gNorm_nonneg a; have hb := gNorm_nonneg b
    have hnat : (gNorm a).toNat * (gNorm b).toNat = p := by
      have ha' : ((gNorm a).toNat : ℤ) = gNorm a := Int.toNat_of_nonneg ha
      have hb' : ((gNorm b).toNat : ℤ) = gNorm b := Int.toNat_of_nonneg hb
      have hz : (((gNorm a).toNat * (gNorm b).toNat : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [ha', hb', ← hm]
      exact Int.ofNat.inj hz
    have hdvd : (gNorm a).toNat ∣ p := ⟨(gNorm b).toNat, hnat.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · left; rw [gUnit_iff_norm_one]; omega
    · right; rw [gUnit_iff_norm_one]
      have hb1 : (gNorm b).toNat = 1 := by
        rw [hp_eq] at hnat
        have : p * (gNorm b).toNat = p * 1 := by rw [hnat, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      omega

/-- Gaussian Integer Ring `ℤ[i]` (`j = 1728` CM) Euclid's Lemma, Prime-Norm Primality &
    Uniqueness of Fermat's Two-Squares Factorization (`UFD` Foundation!). -/
theorem gaussian_zi_euclid_lemma_and_two_squares_ufd :
    (∀ u : ℤ × ℤ, gUnit u ↔ gNorm u = 1) ∧
    (∀ π α β : ℤ × ℤ, gIrred π → gDvd π (gMul α β) → gDvd π α ∨ gDvd π β) ∧
    (∀ (p : ℕ) (π : ℤ × ℤ), Nat.Prime p → gNorm π = p →
      gIrred π ∧ ∀ α β : ℤ × ℤ, gDvd π (gMul α β) → gDvd π α ∨ gDvd π β) ∧
    (∀ (p : ℕ) (π₁ π₂ : ℤ × ℤ), Nat.Prime p → gNorm π₁ = p → gNorm π₂ = p →
      gAssoc π₁ π₂ ∨ gAssoc (gConj π₁) π₂) := by
  refine ⟨gUnit_iff_norm_one, fun _ _ _ h1 h2 => gEuclid_lemma h1 h2, ?_, ?_⟩
  · intro p π hp hN
    have hirr := gPrime_norm_irred hp hN
    exact ⟨hirr, fun _ _ h => gEuclid_lemma hirr h⟩
  · intro p π₁ π₂ hp hN1 hN2
    have hirr2 := gPrime_norm_irred hp hN2
    have hmul_eq : gMul π₁ (gConj π₁) = gMul π₂ (gConj π₂) := by
      have hc1 : gMul π₁ (gConj π₁) = (gNorm π₁, 0) := by unfold gMul gConj gNorm; apply Prod.ext <;> ring
      have hc2 : gMul π₂ (gConj π₂) = (gNorm π₂, 0) := by unfold gMul gConj gNorm; apply Prod.ext <;> ring
      rw [hc1, hc2, hN1, hN2]
    have hdvd : gDvd π₂ (gMul π₁ (gConj π₁)) := ⟨gConj π₂, hmul_eq⟩
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    rcases gEuclid_lemma hirr2 hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      have hNq : gNorm q = 1 := by
        have hm : (p : ℤ) = (p : ℤ) * gNorm q := by
          calc (p : ℤ) = gNorm π₁ := hN1.symm
            _ = gNorm (gMul π₂ q) := by rw [hq]
            _ = gNorm π₂ * gNorm q := gNorm_mul π₂ q
            _ = (p : ℤ) * gNorm q := by rw [hN2]
        nlinarith
      refine ⟨gConj q, (gUnit_iff_norm_one (gConj q)).mpr (by unfold gNorm gConj; linarith [show gNorm q = q.1^2 + q.2^2 from rfl]), ?_⟩
      rw [hq]
      have hqq : gMul (gConj q) q = (1, 0) := by
        have : gMul (gConj q) q = (gNorm q, 0) := by unfold gMul gConj gNorm; apply Prod.ext <;> ring
        rw [this, hNq]
      have hstep : gMul (gConj q) (gMul π₂ q) = gMul π₂ (gMul (gConj q) q) := by
        unfold gMul; apply Prod.ext <;> ring
      rw [hstep, hqq]; unfold gMul; apply Prod.ext <;> ring
    · right
      have hNc1 : gNorm (gConj π₁) = p := by
        have : gNorm (gConj π₁) = gNorm π₁ := by unfold gNorm gConj; ring
        rw [this, hN1]
      have hNq : gNorm q = 1 := by
        have hm : (p : ℤ) = (p : ℤ) * gNorm q := by
          calc (p : ℤ) = gNorm (gConj π₁) := hNc1.symm
            _ = gNorm (gMul π₂ q) := by rw [hq]
            _ = gNorm π₂ * gNorm q := gNorm_mul π₂ q
            _ = (p : ℤ) * gNorm q := by rw [hN2]
        nlinarith
      refine ⟨gConj q, (gUnit_iff_norm_one (gConj q)).mpr (by unfold gNorm gConj; linarith [show gNorm q = q.1^2 + q.2^2 from rfl]), ?_⟩
      rw [hq]
      have hqq : gMul (gConj q) q = (1, 0) := by
        have : gMul (gConj q) q = (gNorm q, 0) := by unfold gMul gConj gNorm; apply Prod.ext <;> ring
        rw [this, hNq]
      have hstep : gMul (gConj q) (gMul π₂ q) = gMul π₂ (gMul (gConj q) q) := by
        unfold gMul; apply Prod.ext <;> ring
      rw [hstep, hqq]; unfold gMul; apply Prod.ext <;> ring

end B49A_1
