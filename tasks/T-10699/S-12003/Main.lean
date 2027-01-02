import Mathlib.Tactic

namespace ECDLP
namespace R10584

/-! # Division-preimage quotient roots need eigenvalue +1

Abstract group-theoretic core of the T-10584 correction. For an additive
commutative group $G$, an additive endomorphism $\pi : G \to G$ (Frobenius-like
action), $P_0$ of prime order $r$, $l$ prime with $l \ne r$, and $T$ with
$l \cdot T = 0$:

* If $\pi(P_0)=P_0$ and $\pi(P_0+T)=-(P_0+T)$ (the sign alternative), then
  $2P_0 \in G[l]$; since $r\ne l$ are distinct primes, $2P_0=0$, so $r\mid 2$,
  which is impossible for odd prime $r$ (we record the necessary exception
  $r\ne2$).
* Hence $\pi(P_0+T)=P_0+T$ implies $\pi(T)=T$ (eigenvalue $+1$).

The argument uses only additivity of $\pi$, its fixing of $P_0$, and the
torsion orders; no elliptic-curve or field-specific machinery is required.
-/

/-- Sign exclusion: for $r$ prime with $r\ne2$ and $l$ a distinct prime, an
additive $\pi$ fixing $P_0$ cannot send $P_0+T$ to its negative when
$P_0$ has order $r$ and $l\cdot T=0$. -/
theorem H1 {G : Type*} [AddCommGroup G] (pi : G →+ G)
    (P0 T : G) (r l : ℕ)
    (hr : Nat.Prime r) (hl : Nat.Prime l)
    (hne : r ≠ l) (hr2 : r ≠ 2)
    (hP0 : addOrderOf P0 = r)
    (hTl : l • T = 0)
    (hfix : pi P0 = P0)
    (hsign : pi (P0 + T) = -(P0 + T)) : False := by
  -- Additivity and hfix give P0 + pi T = -(P0 + T).
  have hsign_eq : P0 + pi T = -(P0 + T) := by
    simpa [map_add, hfix] using hsign
  -- Hence 2*P0 = -(T + pi T).
  have hzero : (2 : ℕ) • P0 + (T + pi T) = 0 := by
    calc
      (2 : ℕ) • P0 + (T + pi T) = (P0 + pi T) + (P0 + T) := by abel
      _ = -(P0 + T) + (P0 + T) := by rw [hsign_eq]
      _ = 0 := neg_add_cancel _
  have h2P : (2 : ℕ) • P0 = -(T + pi T) := by
    -- add -(T+piT) to both sides
    have := congrArg (fun z => z + (-(T + pi T))) hzero
    simpa [add_assoc, add_comm, add_left_comm] using this
  -- It is killed by l: l*(2P0) = -(l*T + l*pi T) = 0.
  have hl2 : l • ((2 : ℕ) • P0) = 0 := by
    rw [h2P]
    have hpiT : l • pi T = 0 := by
      have hmap := map_nsmul pi l T
      rw [hTl] at hmap
      simpa using hmap.symm
    calc
      l • (-(T + pi T)) = -(l • (T + pi T)) := by simp
      _ = -(l • T + l • pi T) := by rw [nsmul_add]
      _ = 0 := by rw [hTl, hpiT, add_zero, neg_zero]
  have hXl : addOrderOf ((2 : ℕ) • P0) ∣ l :=
    addOrderOf_dvd_of_nsmul_eq_zero hl2
  -- It is also killed by r because r*P0 = 0.
  have hXr : addOrderOf ((2 : ℕ) • P0) ∣ r := by
    have h := addOrderOf_smul_dvd (x := P0) (2 : ℕ)
    simpa [hP0] using h
  -- Distinct primes are coprime, so the order divides 1.
  have hcop : Nat.Coprime r l := (Nat.coprime_primes hr hl).mpr hne
  have hgcd : Nat.gcd r l = 1 := hcop.gcd_eq_one
  have hdvd1 : addOrderOf ((2 : ℕ) • P0) ∣ 1 := by
    have h := Nat.dvd_gcd hXr hXl
    simpa [hgcd] using h
  have hord1 : addOrderOf ((2 : ℕ) • P0) = 1 := Nat.dvd_one.mp hdvd1
  have h2zero : (2 : ℕ) • P0 = 0 :=
    AddMonoid.addOrderOf_eq_one_iff.mp hord1
  -- Thus r | 2, contradicting r != 2 for prime r.
  have hr_dvd_two : r ∣ 2 := by
    have h := addOrderOf_dvd_of_nsmul_eq_zero h2zero
    simpa [hP0] using h
  have hr_le_two : r ≤ 2 := Nat.le_of_dvd (by norm_num) hr_dvd_two
  have hr_ge_two : 2 ≤ r := hr.two_le
  have : r = 2 := by omega
  exact hr2 this

/-- Eigenvalue +1: if the quotient root is fixed, $\pi(T)=T$. -/
theorem H1_eigenvalue_one {G : Type*} [AddCommGroup G] (pi : G →+ G)
    (P0 T : G) (hfix : pi P0 = P0)
    (hfixed : pi (P0 + T) = P0 + T) : pi T = T := by
  have hEq : pi P0 + pi T = P0 + T := by
    simpa [map_add] using hfixed
  rw [hfix] at hEq
  exact add_left_cancel hEq

/-- `main` alias for sign exclusion `H1`. -/
theorem main {G : Type*} [AddCommGroup G] (pi : G →+ G)
    (P0 T : G) (r l : ℕ)
    (hr : Nat.Prime r) (hl : Nat.Prime l)
    (hne : r ≠ l) (hr2 : r ≠ 2)
    (hP0 : addOrderOf P0 = r)
    (hTl : l • T = 0)
    (hfix : pi P0 = P0)
    (hsign : pi (P0 + T) = -(P0 + T)) : False :=
  H1 pi P0 T r l hr hl hne hr2 hP0 hTl hfix hsign

end R10584
end ECDLP
