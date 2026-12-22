import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B53A_1

def d7Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def d7Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def d7Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)
def d7Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 2 * z.2 ^ 2
def d7Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = d7Mul d q
def d7Unit (u : ℤ × ℤ) : Prop := d7Norm u = 1
def d7Irred (π : ℤ × ℤ) : Prop :=
  ¬d7Unit π ∧ π ≠ (0, 0) ∧ ∀ u v : ℤ × ℤ, π = d7Mul u v → d7Unit u ∨ d7Unit v

private theorem d7Norm_mul (α β : ℤ × ℤ) : d7Norm (d7Mul α β) = d7Norm α * d7Norm β := by
  unfold d7Norm d7Mul; ring

private theorem d7Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d7Norm z := by
  unfold d7Norm
  have h4 : 4 * (z.1 ^ 2 + z.1 * z.2 + 2 * z.2 ^ 2) = (2 * z.1 + z.2) ^ 2 + 7 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d7Norm_eq_zero_iff (z : ℤ × ℤ) : d7Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold d7Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb; exact Prod.ext (by nlinarith [sq_nonneg a]) rfl
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem d7Unit_iff (u : ℤ × ℤ) : d7Unit u ↔ u = (1, 0) ∨ u = (-1, 0) := by
  rcases u with ⟨a, b⟩; unfold d7Unit d7Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    have hfac : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact Prod.ext (by linarith) rfl
    · right; exact Prod.ext (by linarith) rfl
  · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)

private theorem d7Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = d7Add (d7Mul q β) r ∧ 16 * d7Norm r ≤ 11 * d7Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := d7Norm (c, d)
  have hNpos : 0 < N := by
    have hge := d7Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((d7Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + a * d + 2 * b * d
  set y := b * c - a * d
  set q2 := (2 * y + N) / (2 * N)
  set v := y - N * q2
  set q1 := (2 * x + v + N) / (2 * N)
  set u := x - N * q1
  set w := 2 * u + v
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := d7Sub (a, b) (d7Mul q (c, d))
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
  have hnrN : d7Norm r * N = d7Norm (u, v) := by
    unfold r d7Sub d7Mul d7Norm; dsimp only [u, v, x, y, q, N, d7Norm]; ring
  have h16uv : 16 * d7Norm (u, v) ≤ 11 * N ^ 2 := by
    unfold d7Norm; dsimp only
    have hw2 : w ^ 2 ≤ N ^ 2 := by nlinarith [hw.1, hw.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h16 : 16 * (u ^ 2 + u * v + 2 * v ^ 2) = 4 * w ^ 2 + 7 * (2 * v) ^ 2 := by
      dsimp only [w]; ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r d7Add d7Sub; dsimp only; apply Prod.ext <;> ring

private theorem d7Bezout (α β : ℤ × ℤ) :
    ∃ d u v : ℤ × ℤ, d7Dvd d α ∧ d7Dvd d β ∧ d7Add (d7Mul u α) (d7Mul v β) = d := by
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (d7Norm β).toNat = n →
      ∃ d u v : ℤ × ℤ, d7Dvd d α ∧ d7Dvd d β ∧ d7Add (d7Mul u α) (d7Mul v β) = d := by
    intro n; refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold d7Mul; apply Prod.ext <;> ring
      · unfold d7Mul; apply Prod.ext <;> ring
      · unfold d7Add d7Mul; apply Prod.ext <;> ring
    · rcases d7Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
      have hβ_pos : 0 < d7Norm β := by
        have hge := d7Norm_nonneg β
        have hne : d7Norm β ≠ 0 := fun h0 => hβ0 ((d7Norm_eq_zero_iff β).mp h0)
        omega
      have hr_nn := d7Norm_nonneg r
      have hr_lt : d7Norm r < d7Norm β := by omega
      rcases ih (d7Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : d7Dvd d α := by
        rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨d7Add (d7Mul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold d7Add d7Mul; apply Prod.ext <;> ring
      refine ⟨d, v1, d7Sub u1 (d7Mul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]; unfold d7Add d7Sub d7Mul; apply Prod.ext <;> ring
  exact hmain (d7Norm β).toNat α β rfl

private theorem d7EuclidLemma {π α β : ℤ × ℤ} (hπ : d7Irred π) (hdvd : d7Dvd π (d7Mul α β)) :
    d7Dvd π α ∨ d7Dvd π β := by
  by_cases hα : d7Dvd π α
  · exact Or.inl hα
  · right
    rcases d7Bezout π α with ⟨d, u, v, ⟨q1, hq1⟩, hdα, hbez⟩
    rcases hπ.2.2 d q1 hq1 with hdU | hq1U
    · rcases hdvd with ⟨k, hk⟩
      rcases (d7Unit_iff d).mp hdU with rfl | rfl
      · refine ⟨d7Add (d7Mul u β) (d7Mul v k), ?_⟩
        have h1 : β = d7Mul (1, 0) β := by unfold d7Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : d7Mul (d7Add (d7Mul u π) (d7Mul v α)) β =
            d7Add (d7Mul π (d7Mul u β)) (d7Mul v (d7Mul α β)) := by
          unfold d7Add d7Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold d7Add d7Mul; apply Prod.ext <;> ring
      · refine ⟨d7Sub (0, 0) (d7Add (d7Mul u β) (d7Mul v k)), ?_⟩
        have h1 : β = d7Sub (0, 0) (d7Mul (-1, 0) β) := by unfold d7Sub d7Mul; apply Prod.ext <;> ring
        nth_rw 1 [h1, ← hbez]
        have hlin : d7Mul (d7Add (d7Mul u π) (d7Mul v α)) β =
            d7Add (d7Mul π (d7Mul u β)) (d7Mul v (d7Mul α β)) := by
          unfold d7Add d7Mul; apply Prod.ext <;> ring
        rw [hlin, hk]; unfold d7Add d7Sub d7Mul; apply Prod.ext <;> ring
    · exfalso; apply hα
      rcases hdα with ⟨k2, hk2⟩
      rcases (d7Unit_iff q1).mp hq1U with rfl | rfl
      · refine ⟨k2, ?_⟩; rw [hk2, hq1]; unfold d7Mul; apply Prod.ext <;> ring
      · refine ⟨d7Sub (0, 0) k2, ?_⟩; rw [hk2, hq1]; unfold d7Sub d7Mul; apply Prod.ext <;> ring

private theorem d7PrimeNorm_irred {p : ℕ} (hp : Nat.Prime p) {π : ℤ × ℤ} (hN : d7Norm π = p) :
    d7Irred π := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨by unfold d7Unit; omega, ?_, ?_⟩
  · intro h0; rw [h0] at hN; unfold d7Norm at hN; dsimp only at hN; omega
  · intro u v huv
    have hmul : d7Norm u * d7Norm v = p := by rw [← d7Norm_mul, ← huv, hN]
    have hu0 := d7Norm_nonneg u; have hv0 := d7Norm_nonneg v
    have hnat : (d7Norm u).toNat * (d7Norm v).toNat = p := by
      have : ((d7Norm u).toNat * (d7Norm v).toNat : ℤ) = p := by
        push_cast; rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0, hmul]
      exact Int.ofNat.inj this
    rcases hp.eq_one_or_self_of_dvd (d7Norm u).toNat ⟨(d7Norm v).toNat, hnat.symm⟩ with hu1 | hup
    · left; unfold d7Unit; omega
    · right
      have hv1 : (d7Norm v).toNat = 1 := by
        rw [hup] at hnat; have hp0 : 0 < p := hp.pos; nlinarith
      unfold d7Unit; omega

/-- Heegner CM Ring `ℤ[(1 + √-7)/2]` (`D = -7, j = -3375`) `UFD` Foundation:
    Euclid's Lemma, Prime-Norm Primality & Unique Split-Prime `4*p = u^2 + 7*v^2` Representation. -/
theorem cm_ring_d7_euclid_ufd :
    (∀ π α β : ℤ × ℤ, d7Irred π → d7Dvd π (d7Mul α β) → d7Dvd π α ∨ d7Dvd π β) ∧
    (∀ (p : ℕ) (π : ℤ × ℤ), Nat.Prime p → d7Norm π = p →
      d7Irred π ∧ ∀ α β : ℤ × ℤ, d7Dvd π (d7Mul α β) → d7Dvd π α ∨ d7Dvd π β) ∧
    (∀ (p : ℕ) (a b c d : ℤ), Nat.Prime p →
      a ^ 2 + a * b + 2 * b ^ 2 = p → c ^ 2 + c * d + 2 * d ^ 2 = p →
      (2 * a + b) ^ 2 = (2 * c + d) ^ 2 ∧ b ^ 2 = d ^ 2) := by
  refine ⟨fun π α β hπ hd => d7EuclidLemma hπ hd, ?_, ?_⟩
  · intro p π hp hN
    have hirr := d7PrimeNorm_irred hp hN
    exact ⟨hirr, fun α β hd => d7EuclidLemma hirr hd⟩
  · intro p a b c d hp hab hcd
    have hirr : d7Irred (a, b) := d7PrimeNorm_irred hp hab
    have hprod : d7Mul (a, b) (a + b, -b) = d7Mul (c, d) (c + d, -d) := by
      unfold d7Mul; dsimp only
      apply Prod.ext
      · calc a * (a + b) - 2 * b * -b = a ^ 2 + a * b + 2 * b ^ 2 := by ring
          _ = p := hab
          _ = c ^ 2 + c * d + 2 * d ^ 2 := hcd.symm
          _ = c * (c + d) - 2 * d * -d := by ring
      · ring
    have hdvd : d7Dvd (a, b) (d7Mul (c, d) (c + d, -d)) := ⟨(a + b, -b), hprod.symm⟩
    have hppos : (0 : ℤ) < p := by have := hp.pos; omega
    rcases d7EuclidLemma hirr hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hNq : d7Norm q = 1 := by
        have h1 : d7Norm (c, d) = d7Norm (a, b) * d7Norm q := by rw [hq, d7Norm_mul]
        have hNcd : d7Norm (c, d) = p := hcd
        have hNab : d7Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (d7Unit_iff q).mp hNq with rfl | rfl
      · unfold d7Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
      · unfold d7Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨hc, hd⟩
        rw [hc, hd]; constructor <;> ring
    · have hNq : d7Norm q = 1 := by
        have h1 : d7Norm (c + d, -d) = d7Norm (a, b) * d7Norm q := by rw [hq, d7Norm_mul]
        have hNcd : d7Norm (c + d, -d) = p := by unfold d7Norm; dsimp only; linarith
        have hNab : d7Norm (a, b) = p := hab
        rw [hNcd, hNab] at h1; nlinarith
      rcases (d7Unit_iff q).mp hNq with rfl | rfl
      · unfold d7Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨h1, h2⟩
        have hc : c = a + b := by linarith
        have hd : d = -b := by linarith
        rw [hc, hd]; constructor <;> ring
      · unfold d7Mul at hq; dsimp only at hq
        rcases Prod.mk.inj hq with ⟨h1, h2⟩
        have hc : c = -a - b := by linarith
        have hd : d = b := by linarith
        rw [hc, hd]; constructor <;> ring

end B53A_1
