import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B54A_1

def d11Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def d11Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def d11Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 3 * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)
def d11Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2
def d11Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = d11Mul d q
def d11Unit (u : ℤ × ℤ) : Prop := d11Norm u = 1
def d11Irred (π : ℤ × ℤ) : Prop :=
  ¬d11Unit π ∧ π ≠ (0, 0) ∧ ∀ u v : ℤ × ℤ, π = d11Mul u v → d11Unit u ∨ d11Unit v

private theorem d11Norm_mul (α β : ℤ × ℤ) : d11Norm (d11Mul α β) = d11Norm α * d11Norm β := by
  unfold d11Norm d11Mul; ring

private theorem d11Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d11Norm z := by
  unfold d11Norm
  have h4 : 4 * (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) = (2 * z.1 + z.2) ^ 2 + 11 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d11Norm_eq_zero_iff (z : ℤ × ℤ) : d11Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold d11Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb; exact Prod.ext (by nlinarith [sq_nonneg a]) rfl
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem d11Unit_iff (u : ℤ × ℤ) : d11Unit u ↔ u = (1, 0) ∨ u = (-1, 0) := by
  rcases u with ⟨a, b⟩; unfold d11Unit d11Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 4 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    have hfac : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact Prod.ext (by linarith) rfl
    · right; exact Prod.ext (by linarith) rfl
  · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)

private theorem d11Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = d11Add (d11Mul q β) r ∧ 16 * d11Norm r ≤ 15 * d11Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := d11Norm (c, d)
  have hNpos : 0 < N := by
    have hge := d11Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((d11Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + a * d + 3 * b * d
  set y := b * c - a * d
  set q2 := (2 * y + N) / (2 * N)
  set v := y - N * q2
  set q1 := (2 * x + v + N) / (2 * N)
  set u := x - N * q1
  set w := 2 * u + v
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := d11Sub (a, b) (d11Mul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hv : -N ≤ 2 * v ∧ 2 * v ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hw : -N ≤ w ∧ w ≤ N := by
    have hdiv : 2 * x + v + N = (2 * N) * q1 + (2 * x + v + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + v + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * x + v + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * x + v + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    have hw_eq : w = (2 * x + v) - (2 * N) * q1 := by dsimp only [w, u]; ring
    constructor <;> linarith
  have hnrN : d11Norm r * N = d11Norm (u, v) := by
    unfold r d11Sub d11Mul d11Norm; dsimp only [u, v, x, y, q, N, d11Norm]; ring
  have h16uv : 16 * d11Norm (u, v) ≤ 15 * N ^ 2 := by
    unfold d11Norm; dsimp only
    have hw2 : w ^ 2 ≤ N ^ 2 := by nlinarith [hw.1, hw.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h16 : 16 * (u ^ 2 + u * v + 3 * v ^ 2) = 4 * w ^ 2 + 11 * (2 * v) ^ 2 := by
      dsimp only [w]; ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r d11Add d11Sub; dsimp only; apply Prod.ext <;> ring

private theorem d11Bezout (α β : ℤ × ℤ) :
    ∃ d u v : ℤ × ℤ, d11Dvd d α ∧ d11Dvd d β ∧ d11Add (d11Mul u α) (d11Mul v β) = d := by
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (d11Norm β).toNat = n →
      ∃ d u v : ℤ × ℤ, d11Dvd d α ∧ d11Dvd d β ∧ d11Add (d11Mul u α) (d11Mul v β) = d := by
    intro n; refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold d11Mul; apply Prod.ext <;> ring
      · unfold d11Mul; apply Prod.ext <;> ring
      · unfold d11Add d11Mul; apply Prod.ext <;> ring
    · rcases d11Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
      have hβ_pos : 0 < d11Norm β := by
        have hge := d11Norm_nonneg β
        have hne : d11Norm β ≠ 0 := fun h0 => hβ0 ((d11Norm_eq_zero_iff β).mp h0)
        omega
      have hr_nn := d11Norm_nonneg r
      have hr_lt : d11Norm r < d11Norm β := by omega
      rcases ih (d11Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : d11Dvd d α := by
        rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨d11Add (d11Mul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold d11Add d11Mul; apply Prod.ext <;> ring
      refine ⟨d, v1, d11Sub u1 (d11Mul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]; unfold d11Add d11Sub d11Mul; apply Prod.ext <;> ring
  exact hmain (d11Norm β).toNat α β rfl

private theorem d11EuclidLemma {π α β : ℤ × ℤ} (hπ : d11Irred π) (hdvd : d11Dvd π (d11Mul α β)) :
    d11Dvd π α ∨ d11Dvd π β := by
  by_cases hα : d11Dvd π α
  · exact Or.inl hα
  · right
    rcases d11Bezout π α with ⟨d, u, v, ⟨q1, hq1⟩, hdα, hbez⟩
    rcases hπ.2.2 d q1 hq1 with hdU | hq1U
    · rcases hdvd with ⟨k, hk⟩
      rcases (d11Unit_iff d).mp hdU with rfl | rfl
      · refine ⟨d11Add (d11Mul u β) (d11Mul v k), ?_⟩
        have h1 : β = d11Mul (1, 0) β := by unfold d11Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : d11Mul (d11Add (d11Mul u π) (d11Mul v α)) β =
            d11Add (d11Mul π (d11Mul u β)) (d11Mul v (d11Mul α β)) := by
          unfold d11Add d11Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold d11Add d11Mul; apply Prod.ext <;> ring
      · refine ⟨d11Sub (0, 0) (d11Add (d11Mul u β) (d11Mul v k)), ?_⟩
        have h1 : β = d11Sub (0, 0) (d11Mul (-1, 0) β) := by unfold d11Sub d11Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : d11Mul (d11Add (d11Mul u π) (d11Mul v α)) β =
            d11Add (d11Mul π (d11Mul u β)) (d11Mul v (d11Mul α β)) := by
          unfold d11Add d11Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold d11Add d11Sub d11Mul; apply Prod.ext <;> ring
    · exfalso; apply hα
      rcases hdα with ⟨k2, hk2⟩
      rcases (d11Unit_iff q1).mp hq1U with rfl | rfl
      · refine ⟨k2, ?_⟩; rw [hk2, hq1]; unfold d11Mul; apply Prod.ext <;> ring
      · refine ⟨d11Sub (0, 0) k2, ?_⟩; rw [hk2, hq1]; unfold d11Sub d11Mul; apply Prod.ext <;> ring

private theorem d11PrimeNorm_irred {p : ℕ} (hp : Nat.Prime p) {π : ℤ × ℤ} (hN : d11Norm π = p) :
    d11Irred π := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨by unfold d11Unit; omega, ?_, ?_⟩
  · intro h0; rw [h0] at hN; unfold d11Norm at hN; dsimp only at hN; omega
  · intro u v huv
    have hmul : d11Norm u * d11Norm v = p := by rw [← d11Norm_mul, ← huv, hN]
    have hu0 := d11Norm_nonneg u; have hv0 := d11Norm_nonneg v
    have hnat : (d11Norm u).toNat * (d11Norm v).toNat = p := by
      have : ((d11Norm u).toNat * (d11Norm v).toNat : ℤ) = p := by
        push_cast; rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0, hmul]
      exact Int.ofNat.inj this
    rcases hp.eq_one_or_self_of_dvd (d11Norm u).toNat ⟨(d11Norm v).toNat, hnat.symm⟩ with hu1 | hup
    · left; unfold d11Unit; omega
    · right
      have hv1 : (d11Norm v).toNat = 1 := by
        rw [hup] at hnat; have hp0 : 0 < p := hp.pos; nlinarith
      unfold d11Unit; omega

/-- 5th & Final Norm-Euclidean Imaginary Quadratic CM Ring `ℤ[(1 + √-11)/2]` (`D = -11, j = -32768`)
    `UFD` Foundation: Euclid's Lemma, Prime-Norm Primality & Unique `4*p = u^2 + 11*v^2` Factorization. -/
theorem cm_ring_d11_euclid_ufd :
    (∀ π α β : ℤ × ℤ, d11Irred π → d11Dvd π (d11Mul α β) → d11Dvd π α ∨ d11Dvd π β) ∧
    (∀ (p : ℕ) (π : ℤ × ℤ), Nat.Prime p → d11Norm π = p →
      d11Irred π ∧ ∀ α β : ℤ × ℤ, d11Dvd π (d11Mul α β) → d11Dvd π α ∨ d11Dvd π β) ∧
    (∀ (p : ℕ) (a b c d : ℤ), Nat.Prime p →
      a ^ 2 + a * b + 3 * b ^ 2 = p → c ^ 2 + c * d + 3 * d ^ 2 = p →
      (2 * a + b) ^ 2 = (2 * c + d) ^ 2 ∧ b ^ 2 = d ^ 2) := by
  refine ⟨fun π α β hπ hd => d11EuclidLemma hπ hd, ?_, ?_⟩
  · intro p π hp hN
    have hirr := d11PrimeNorm_irred hp hN
    exact ⟨hirr, fun α β hd => d11EuclidLemma hirr hd⟩
  · intro p a b c d hp hab hcd
    have hirr : d11Irred (a, b) := d11PrimeNorm_irred hp hab
    have hprod : d11Mul (a, b) (a + b, -b) = d11Mul (c, d) (c + d, -d) := by
      unfold d11Mul; dsimp only
      apply Prod.ext
      · calc a * (a + b) - 3 * b * -b = a ^ 2 + a * b + 3 * b ^ 2 := by ring
          _ = p := hab
          _ = c ^ 2 + c * d + 3 * d ^ 2 := hcd.symm
          _ = c * (c + d) - 3 * d * -d := by ring
      · ring
    have hdvd : d11Dvd (a, b) (d11Mul (c, d) (c + d, -d)) := ⟨(a + b, -b), hprod.symm⟩
    have hppos : (0 : ℤ) < p := by have := hp.pos; omega
    rcases d11EuclidLemma hirr hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hNq : d11Norm q = 1 := by
        have h1 : d11Norm (c, d) = d11Norm (a, b) * d11Norm q := by rw [hq, d11Norm_mul]
        have hNcd : d11Norm (c, d) = p := hcd
        have hNab : d11Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (d11Unit_iff q).mp hNq with rfl | rfl
      · unfold d11Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
      · unfold d11Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
    · have hNq : d11Norm q = 1 := by
        have h1 : d11Norm (c + d, -d) = d11Norm (a, b) * d11Norm q := by rw [hq, d11Norm_mul]
        have hNcd : d11Norm (c + d, -d) = p := by unfold d11Norm; dsimp only; linarith
        have hNab : d11Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (d11Unit_iff q).mp hNq with rfl | rfl
      · unfold d11Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨h1, h2⟩
        have hc : c = a + b := by linarith
        have hd : d = -b := by linarith
        rw [hc, hd]; constructor <;> ring
      · unfold d11Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨h1, h2⟩
        have hc : c = -a - b := by linarith
        have hd : d = b := by linarith
        rw [hc, hd]; constructor <;> ring

end B54A_1
