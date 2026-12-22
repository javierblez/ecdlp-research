import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B48H_1

def eAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def eSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eDvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = eMul d q
def eUnit (u : ℤ × ℤ) : Prop := ∃ v : ℤ × ℤ, eMul u v = (1, 0)
def eAssoc (α β : ℤ × ℤ) : Prop := ∃ u : ℤ × ℤ, eUnit u ∧ β = eMul u α
def eIrred (π : ℤ × ℤ) : Prop :=
  π ≠ (0, 0) ∧ ¬eUnit π ∧ ∀ a b : ℤ × ℤ, π = eMul a b → eUnit a ∨ eUnit b

private theorem eNorm_mul (z w : ℤ × ℤ) : eNorm (eMul z w) = eNorm z * eNorm w := by
  unfold eNorm eMul; ring

private theorem eNorm_nonneg (z : ℤ × ℤ) : 0 ≤ eNorm z := by
  rcases z with ⟨a, b⟩; unfold eNorm; dsimp only
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private theorem eNorm_eq_zero_iff (z : ℤ × ℤ) : eNorm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold eNorm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by
      linarith [show 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 by ring]
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
    exact Prod.ext ha hb
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem eUnit_iff_norm_one (u : ℤ × ℤ) : eUnit u ↔ eNorm u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hm : eNorm u * eNorm v = 1 := by
      rw [← eNorm_mul, hv]; unfold eNorm; ring
    have hu := eNorm_nonneg u; have hv' := eNorm_nonneg v
    have hvpos : 1 ≤ eNorm v := by
      by_contra hlt
      have hv0 : eNorm v = 0 := by omega
      rw [hv0, mul_zero] at hm; omega
    nlinarith
  · intro h
    refine ⟨eConj u, ?_⟩
    unfold eMul eConj
    apply Prod.ext
    · dsimp only
      have : u.1 * (u.1 - u.2) - u.2 * -u.2 = eNorm u := by unfold eNorm; ring
      rw [this, h]
    · dsimp only; ring

private theorem eEuclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = eAdd (eMul q β) r ∧ eNorm r < eNorm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := eNorm (c, d)
  have hNpos : 0 < N := by
    have hge := eNorm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((eNorm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c - a * d + b * d; set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N); set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2); set r : ℤ × ℤ := eSub (a, b) (eMul q (c, d))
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
  have hnrN : eNorm r * N = eNorm (u, v) := by
    unfold r eSub eMul eNorm; dsimp only [u, v, x, y, q, N, eNorm]; ring
  have h4uv : 4 * eNorm (u, v) ≤ 3 * N ^ 2 := by
    unfold eNorm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have huv : -(N ^ 2) ≤ (2 * u) * (2 * v) ∧ (2 * u) * (2 * v) ≤ N ^ 2 := by
      constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h4 : 4 * (u ^ 2 - u * v + v ^ 2) = (2 * u) ^ 2 - (2 * u) * (2 * v) + (2 * v) ^ 2 := by ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r eAdd eSub; dsimp only; apply Prod.ext <;> ring

private theorem eBezout (α β : ℤ × ℤ) :
    ∃ d u v : ℤ × ℤ, eDvd d α ∧ eDvd d β ∧ eAdd (eMul u α) (eMul v β) = d := by
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (eNorm β).toNat = n →
      ∃ d u v : ℤ × ℤ, eDvd d α ∧ eDvd d β ∧ eAdd (eMul u α) (eMul v β) = d := by
    intro n; refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold eMul; apply Prod.ext <;> ring
      · unfold eMul; apply Prod.ext <;> ring
      · unfold eAdd eMul; apply Prod.ext <;> ring
    · rcases eEuclid α β hβ0 with ⟨q, r, hα_eq, hr_lt⟩
      have hβ_nn := eNorm_nonneg β; have hr_nn := eNorm_nonneg r
      rcases ih (eNorm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : eDvd d α := by
        rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨eAdd (eMul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold eAdd eMul; apply Prod.ext <;> ring
      refine ⟨d, v1, eSub u1 (eMul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]; unfold eAdd eSub eMul; apply Prod.ext <;> ring
  exact hmain (eNorm β).toNat α β rfl

private theorem eEuclid_lemma {π α β : ℤ × ℤ} (hirr : eIrred π) (hdvd : eDvd π (eMul α β)) :
    eDvd π α ∨ eDvd π β := by
  rcases eBezout π α with ⟨d, u, v, ⟨q, hπ⟩, ⟨k, hα⟩, hbez⟩
  rcases hirr.2.2 d q hπ with hdu | hqu
  · right
    rcases hdu with ⟨d', hd'⟩
    rcases hdvd with ⟨m, hm⟩
    refine ⟨eAdd (eMul (eMul d' u) β) (eMul (eMul d' v) m), ?_⟩
    have h1 : eMul d' (eAdd (eMul u π) (eMul v α)) = (1, 0) := by
      rw [hbez]
      calc eMul d' d = eMul d d' := by unfold eMul; apply Prod.ext <;> ring
        _ = (1, 0) := hd'
    have h1_1 : (eMul d' (eAdd (eMul u π) (eMul v α))).1 = 1 := congrArg Prod.fst h1
    have h1_2 : (eMul d' (eAdd (eMul u π) (eMul v α))).2 = 0 := congrArg Prod.snd h1
    have hβ_eq : β = eMul (eMul d' (eAdd (eMul u π) (eMul v α))) β := by
      rw [h1]; unfold eMul; apply Prod.ext <;> ring
    nth_rw 1 [hβ_eq]
    have hstep : eMul (eMul d' (eAdd (eMul u π) (eMul v α))) β =
        eAdd (eMul π (eMul (eMul d' u) β)) (eMul (eMul d' v) (eMul α β)) := by
      unfold eAdd eMul; apply Prod.ext <;> ring
    rw [hstep, hm]
    unfold eAdd eMul; apply Prod.ext <;> ring
  · left
    rcases hqu with ⟨q', hq'⟩
    refine ⟨eMul q' k, ?_⟩
    rw [hα, hπ]
    have hqq : eMul q q' = (1, 0) := hq'
    have hstep : eMul (eMul d q) (eMul q' k) = eMul (eMul d (eMul q q')) k := by
      unfold eMul; apply Prod.ext <;> ring
    rw [hstep, hqq]
    unfold eMul; apply Prod.ext <;> ring

private theorem ePrime_norm_irred {p : ℕ} (hp : Nat.Prime p) {π : ℤ × ℤ} (hN : eNorm π = p) :
    eIrred π := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [h0] at hN; unfold eNorm at hN; dsimp only at hN; omega
  · intro hu; rw [eUnit_iff_norm_one, hN] at hu; omega
  · intro a b hab
    have hm : (p : ℤ) = eNorm a * eNorm b := by rw [← hN, hab, eNorm_mul]
    have ha := eNorm_nonneg a; have hb := eNorm_nonneg b
    have hnat : (eNorm a).toNat * (eNorm b).toNat = p := by
      have ha' : ((eNorm a).toNat : ℤ) = eNorm a := Int.toNat_of_nonneg ha
      have hb' : ((eNorm b).toNat : ℤ) = eNorm b := Int.toNat_of_nonneg hb
      have hz : (((eNorm a).toNat * (eNorm b).toNat : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [ha', hb', ← hm]
      exact Int.ofNat.inj hz
    have hdvd : (eNorm a).toNat ∣ p := ⟨(eNorm b).toNat, hnat.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · left; rw [eUnit_iff_norm_one]; omega
    · right; rw [eUnit_iff_norm_one]
      have hb1 : (eNorm b).toNat = 1 := by
        rw [hp_eq] at hnat
        have : p * (eNorm b).toNat = p * 1 := by rw [hnat, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      omega

/-- Eisenstein Ring `ℤ[ω]` (`j = 0` CM) Euclid's Lemma, Prime-Norm Irreducibility/Primality &
    Unique Factorization of Rational Split Primes up to `G_6`-Units and Conjugation (`UFD` Foundation!). -/
theorem eisenstein_euclid_lemma_and_unique_prime_factorization :
    (∀ u : ℤ × ℤ, eUnit u ↔ eNorm u = 1) ∧
    (∀ π α β : ℤ × ℤ, eIrred π → eDvd π (eMul α β) → eDvd π α ∨ eDvd π β) ∧
    (∀ (p : ℕ) (π : ℤ × ℤ), Nat.Prime p → eNorm π = p →
      eIrred π ∧ ∀ α β : ℤ × ℤ, eDvd π (eMul α β) → eDvd π α ∨ eDvd π β) ∧
    (∀ (p : ℕ) (π₁ π₂ : ℤ × ℤ), Nat.Prime p → eNorm π₁ = p → eNorm π₂ = p →
      eAssoc π₁ π₂ ∨ eAssoc (eConj π₁) π₂) := by
  refine ⟨eUnit_iff_norm_one, fun _ _ _ h1 h2 => eEuclid_lemma h1 h2, ?_, ?_⟩
  · intro p π hp hN
    have hirr := ePrime_norm_irred hp hN
    exact ⟨hirr, fun _ _ h => eEuclid_lemma hirr h⟩
  · intro p π₁ π₂ hp hN1 hN2
    have hirr2 := ePrime_norm_irred hp hN2
    have hmul_eq : eMul π₁ (eConj π₁) = eMul π₂ (eConj π₂) := by
      have hc1 : eMul π₁ (eConj π₁) = (eNorm π₁, 0) := by unfold eMul eConj eNorm; apply Prod.ext <;> ring
      have hc2 : eMul π₂ (eConj π₂) = (eNorm π₂, 0) := by unfold eMul eConj eNorm; apply Prod.ext <;> ring
      rw [hc1, hc2, hN1, hN2]
    have hdvd : eDvd π₂ (eMul π₁ (eConj π₁)) := ⟨eConj π₂, hmul_eq⟩
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    rcases eEuclid_lemma hirr2 hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      have hNq : eNorm q = 1 := by
        have hm : (p : ℤ) = (p : ℤ) * eNorm q := by
          calc (p : ℤ) = eNorm π₁ := hN1.symm
            _ = eNorm (eMul π₂ q) := by rw [hq]
            _ = eNorm π₂ * eNorm q := eNorm_mul π₂ q
            _ = (p : ℤ) * eNorm q := by rw [hN2]
        nlinarith
      refine ⟨eConj q, (eUnit_iff_norm_one (eConj q)).mpr (by unfold eNorm eConj; linarith [show eNorm q = q.1^2 - q.1*q.2 + q.2^2 from rfl]), ?_⟩
      rw [hq]
      have hqq : eMul (eConj q) q = (1, 0) := by
        have : eMul (eConj q) q = (eNorm q, 0) := by unfold eMul eConj eNorm; apply Prod.ext <;> ring
        rw [this, hNq]
      have hstep : eMul (eConj q) (eMul π₂ q) = eMul π₂ (eMul (eConj q) q) := by
        unfold eMul; apply Prod.ext <;> ring
      rw [hstep, hqq]; unfold eMul; apply Prod.ext <;> ring
    · right
      have hNc1 : eNorm (eConj π₁) = p := by
        have : eNorm (eConj π₁) = eNorm π₁ := by unfold eNorm eConj; ring
        rw [this, hN1]
      have hNq : eNorm q = 1 := by
        have hm : (p : ℤ) = (p : ℤ) * eNorm q := by
          calc (p : ℤ) = eNorm (eConj π₁) := hNc1.symm
            _ = eNorm (eMul π₂ q) := by rw [hq]
            _ = eNorm π₂ * eNorm q := eNorm_mul π₂ q
            _ = (p : ℤ) * eNorm q := by rw [hN2]
        nlinarith
      refine ⟨eConj q, (eUnit_iff_norm_one (eConj q)).mpr (by unfold eNorm eConj; linarith [show eNorm q = q.1^2 - q.1*q.2 + q.2^2 from rfl]), ?_⟩
      rw [hq]
      have hqq : eMul (eConj q) q = (1, 0) := by
        have : eMul (eConj q) q = (eNorm q, 0) := by unfold eMul eConj eNorm; apply Prod.ext <;> ring
        rw [this, hNq]
      have hstep : eMul (eConj q) (eMul π₂ q) = eMul π₂ (eMul (eConj q) q) := by
        unfold eMul; apply Prod.ext <;> ring
      rw [hstep, hqq]; unfold eMul; apply Prod.ext <;> ring

end B48H_1
