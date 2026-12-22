import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B52A_1

def z2Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def z2Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def z2Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def z2Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + 2 * z.2 ^ 2
def z2Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = z2Mul d q
def z2Unit (u : ℤ × ℤ) : Prop := z2Norm u = 1
def z2Irred (π : ℤ × ℤ) : Prop :=
  ¬z2Unit π ∧ π ≠ (0, 0) ∧ ∀ u v : ℤ × ℤ, π = z2Mul u v → z2Unit u ∨ z2Unit v

private theorem z2Norm_mul (α β : ℤ × ℤ) : z2Norm (z2Mul α β) = z2Norm α * z2Norm β := by
  unfold z2Norm z2Mul; ring

private theorem z2Norm_nonneg (z : ℤ × ℤ) : 0 ≤ z2Norm z := by
  unfold z2Norm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem z2Norm_eq_zero_iff (z : ℤ × ℤ) : z2Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold z2Norm; dsimp only
  constructor
  · intro h; exact Prod.ext (by nlinarith [sq_nonneg a, sq_nonneg b]) (by nlinarith [sq_nonneg a, sq_nonneg b])
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem z2Unit_iff (u : ℤ × ℤ) : z2Unit u ↔ u = (1, 0) ∨ u = (-1, 0) := by
  rcases u with ⟨a, b⟩; unfold z2Unit z2Norm; dsimp only
  constructor
  · intro h
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst hb
    have hfac : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact Prod.ext (by linarith) rfl
    · right; exact Prod.ext (by linarith) rfl
  · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)

private theorem z2Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = z2Add (z2Mul q β) r ∧ 4 * z2Norm r ≤ 3 * z2Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := z2Norm (c, d)
  have hNpos : 0 < N := by
    have hge := z2Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((z2Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + 2 * b * d
  set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N)
  set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := z2Sub (a, b) (z2Mul q (c, d))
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
  have hnrN : z2Norm r * N = z2Norm (u, v) := by
    unfold r z2Sub z2Mul z2Norm; dsimp only [u, v, x, y, q, N, z2Norm]; ring
  have h4uv : 4 * z2Norm (u, v) ≤ 3 * N ^ 2 := by
    unfold z2Norm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h4 : 4 * (u ^ 2 + 2 * v ^ 2) = (2 * u) ^ 2 + 2 * (2 * v) ^ 2 := by ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r z2Add z2Sub; dsimp only; apply Prod.ext <;> ring

private theorem z2Bezout (α β : ℤ × ℤ) :
    ∃ d u v : ℤ × ℤ, z2Dvd d α ∧ z2Dvd d β ∧ z2Add (z2Mul u α) (z2Mul v β) = d := by
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (z2Norm β).toNat = n →
      ∃ d u v : ℤ × ℤ, z2Dvd d α ∧ z2Dvd d β ∧ z2Add (z2Mul u α) (z2Mul v β) = d := by
    intro n; refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold z2Mul; apply Prod.ext <;> ring
      · unfold z2Mul; apply Prod.ext <;> ring
      · unfold z2Add z2Mul; apply Prod.ext <;> ring
    · rcases z2Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
      have hβ_pos : 0 < z2Norm β := by
        have hge := z2Norm_nonneg β
        have hne : z2Norm β ≠ 0 := fun h0 => hβ0 ((z2Norm_eq_zero_iff β).mp h0)
        omega
      have hr_nn := z2Norm_nonneg r
      have hr_lt : z2Norm r < z2Norm β := by omega
      rcases ih (z2Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : z2Dvd d α := by
        rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨z2Add (z2Mul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold z2Add z2Mul; apply Prod.ext <;> ring
      refine ⟨d, v1, z2Sub u1 (z2Mul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]; unfold z2Add z2Sub z2Mul; apply Prod.ext <;> ring
  exact hmain (z2Norm β).toNat α β rfl

private theorem z2EuclidLemma {π α β : ℤ × ℤ} (hπ : z2Irred π) (hdvd : z2Dvd π (z2Mul α β)) :
    z2Dvd π α ∨ z2Dvd π β := by
  by_cases hα : z2Dvd π α
  · exact Or.inl hα
  · right
    rcases z2Bezout π α with ⟨d, u, v, ⟨q1, hq1⟩, hdα, hbez⟩
    rcases hπ.2.2 d q1 hq1 with hdU | hq1U
    · rcases hdvd with ⟨k, hk⟩
      rcases (z2Unit_iff d).mp hdU with rfl | rfl
      · refine ⟨z2Add (z2Mul u β) (z2Mul v k), ?_⟩
        have h1 : β = z2Mul (1, 0) β := by unfold z2Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : z2Mul (z2Add (z2Mul u π) (z2Mul v α)) β =
            z2Add (z2Mul π (z2Mul u β)) (z2Mul v (z2Mul α β)) := by
          unfold z2Add z2Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold z2Add z2Mul; apply Prod.ext <;> ring
      · refine ⟨z2Sub (0, 0) (z2Add (z2Mul u β) (z2Mul v k)), ?_⟩
        have h1 : β = z2Sub (0, 0) (z2Mul (-1, 0) β) := by unfold z2Sub z2Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : z2Mul (z2Add (z2Mul u π) (z2Mul v α)) β =
            z2Add (z2Mul π (z2Mul u β)) (z2Mul v (z2Mul α β)) := by
          unfold z2Add z2Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold z2Add z2Sub z2Mul; apply Prod.ext <;> ring
    · exfalso; apply hα
      rcases hdα with ⟨k2, hk2⟩
      rcases (z2Unit_iff q1).mp hq1U with rfl | rfl
      · refine ⟨k2, ?_⟩
        rw [hk2, hq1]; unfold z2Mul; apply Prod.ext <;> ring
      · refine ⟨z2Sub (0, 0) k2, ?_⟩
        rw [hk2, hq1]; unfold z2Sub z2Mul; apply Prod.ext <;> ring

private theorem z2PrimeNorm_irred {p : ℕ} (hp : Nat.Prime p) {π : ℤ × ℤ} (hN : z2Norm π = p) :
    z2Irred π := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨by unfold z2Unit; omega, ?_, ?_⟩
  · intro h0; rw [h0] at hN; unfold z2Norm at hN; dsimp only at hN; omega
  · intro u v huv
    have hmul : z2Norm u * z2Norm v = p := by rw [← z2Norm_mul, ← huv, hN]
    have hu0 := z2Norm_nonneg u; have hv0 := z2Norm_nonneg v
    have hnat : (z2Norm u).toNat * (z2Norm v).toNat = p := by
      have : ((z2Norm u).toNat * (z2Norm v).toNat : ℤ) = p := by
        push_cast; rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0, hmul]
      exact Int.ofNat.inj this
    rcases hp.eq_one_or_self_of_dvd (z2Norm u).toNat ⟨(z2Norm v).toNat, hnat.symm⟩ with hu1 | hup
    · left; unfold z2Unit; omega
    · right
      have hv1 : (z2Norm v).toNat = 1 := by
        rw [hup] at hnat
        have hp0 : 0 < p := hp.pos
        nlinarith
      unfold z2Unit; omega

/-- Bandersnatch CM Ring `ℤ[√-2]` (`D = -8, j = 8000`) `UFD` Foundation:
    Euclid's Lemma, Prime-Norm Primality & Euler's Unique Split-Prime `p = a^2 + 2*b^2` Representation. -/
theorem bandersnatch_zsqrt_neg2_euclid_ufd :
    (∀ π α β : ℤ × ℤ, z2Irred π → z2Dvd π (z2Mul α β) → z2Dvd π α ∨ z2Dvd π β) ∧
    (∀ (p : ℕ) (π : ℤ × ℤ), Nat.Prime p → z2Norm π = p →
      z2Irred π ∧ ∀ α β : ℤ × ℤ, z2Dvd π (z2Mul α β) → z2Dvd π α ∨ z2Dvd π β) ∧
    (∀ (p : ℕ) (a b c d : ℤ), Nat.Prime p →
      a ^ 2 + 2 * b ^ 2 = p → c ^ 2 + 2 * d ^ 2 = p → a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2) := by
  refine ⟨fun π α β hπ hd => z2EuclidLemma hπ hd, ?_, ?_⟩
  · intro p π hp hN
    have hirr := z2PrimeNorm_irred hp hN
    exact ⟨hirr, fun α β hd => z2EuclidLemma hirr hd⟩
  · intro p a b c d hp hab hcd
    have hirr : z2Irred (a, b) := z2PrimeNorm_irred hp hab
    have hprod : z2Mul (a, b) (a, -b) = z2Mul (c, d) (c, -d) := by
      unfold z2Mul; dsimp only
      apply Prod.ext
      · calc a * a - 2 * b * -b = a ^ 2 + 2 * b ^ 2 := by ring
          _ = p := hab
          _ = c ^ 2 + 2 * d ^ 2 := hcd.symm
          _ = c * c - 2 * d * -d := by ring
      · ring
    have hdvd : z2Dvd (a, b) (z2Mul (c, d) (c, -d)) := ⟨(a, -b), hprod.symm⟩
    have hppos : (0 : ℤ) < p := by have := hp.pos; omega
    rcases z2EuclidLemma hirr hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hNq : z2Norm q = 1 := by
        have h1 : z2Norm (c, d) = z2Norm (a, b) * z2Norm q := by rw [hq, z2Norm_mul]
        have hNcd : z2Norm (c, d) = p := hcd
        have hNab : z2Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (z2Unit_iff q).mp hNq with rfl | rfl
      · unfold z2Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
      · unfold z2Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
    · have hNq : z2Norm q = 1 := by
        have h1 : z2Norm (c, -d) = z2Norm (a, b) * z2Norm q := by rw [hq, z2Norm_mul]
        have hNcd : z2Norm (c, -d) = p := by unfold z2Norm; dsimp only; linarith
        have hNab : z2Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (z2Unit_iff q).mp hNq with rfl | rfl
      · unfold z2Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        have hd' : d = -b := by linarith
        rw [hc, hd']; constructor <;> ring
      · unfold z2Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        have hd' : d = b := by linarith
        rw [hc, hd']; constructor <;> ring

end B52A_1
