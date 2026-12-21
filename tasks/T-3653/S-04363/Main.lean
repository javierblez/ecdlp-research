import Mathlib

namespace PohligHellman

variable {G : Type*} [AddCommGroup G]

/-- Pohlig-Hellman subgroup projection: if Q = x•P, (m*n)•P = 0 and x = r1 mod m,
then n•Q = r1•(n•P). -/
theorem pohlig_hellman_subgroup_projection (P Q : G) (m n x r1 : ℤ)
    (hQ : Q = x • P) (hord : (m * n) • P = 0)
    (hdiv : m ∣ (x - r1)) :
    n • Q = r1 • (n • P) := by
  obtain ⟨a, ha⟩ := hdiv
  have hdiff : n • Q - r1 • (n • P) = (n * (x - r1)) • P := by
    rw [hQ, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hzero : (n * (x - r1)) • P = 0 := by
    rw [ha]
    have hcoef : n * (m * a) = a * (m * n) := by ring
    rw [hcoef, mul_smul, hord, smul_zero]
  have hz : n • Q - r1 • (n • P) = 0 := by rw [hdiff, hzero]
  exact sub_eq_zero.mp hz

/-- Bezout CRT reconstruction: if u*m + v*n = 1 and x equals r1 mod m and r2 mod n,
then x_crt = r1*(v*n) + r2*(u*m) is congruent to x mod m*n and x_crt•P = Q. -/
theorem pohlig_hellman_bezout_crt (P Q : G) (m n x r1 r2 u v : ℤ)
    (hQ : Q = x • P) (hord : (m * n) • P = 0)
    (hbez : u * m + v * n = 1)
    (hm : m ∣ (x - r1)) (hn : n ∣ (x - r2)) :
    let x_crt := r1 * (v * n) + r2 * (u * m)
    (m * n) ∣ (x_crt - x) ∧ x_crt • P = Q := by
  intro x_crt
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have hx1 : x = r1 + m * a := by linarith
  have hx2 : x = r2 + n * b := by linarith
  have hvn : v * n = 1 - u * m := by linarith
  have hum : u * m = 1 - v * n := by linarith
  have hDm : x_crt - x = m * (u * (r2 - r1) - a) := by
    unfold x_crt
    rw [hx1, hvn]
    ring
  have hDn : x_crt - x = n * (v * (r1 - r2) - b) := by
    unfold x_crt
    rw [hx2, hum]
    ring
  have hDmn : (m * n) ∣ (x_crt - x) := by
    refine ⟨u * (v * (r1 - r2) - b) + v * (u * (r2 - r1) - a), ?_⟩
    have hmul : (x_crt - x) * (u * m + v * n) =
        m * n * (u * (v * (r1 - r2) - b) + v * (u * (r2 - r1) - a)) := by
      calc
        (x_crt - x) * (u * m + v * n) =
            u * m * (x_crt - x) + v * n * (x_crt - x) := by ring
        _ = u * m * (n * (v * (r1 - r2) - b)) + v * n * (x_crt - x) := by rw [hDn]
        _ = u * m * (n * (v * (r1 - r2) - b)) +
              v * n * (m * (u * (r2 - r1) - a)) := by rw [hDm]
        _ = m * n * (u * (v * (r1 - r2) - b) +
              v * (u * (r2 - r1) - a)) := by ring
    calc
      x_crt - x = (x_crt - x) * 1 := by ring
      _ = (x_crt - x) * (u * m + v * n) := by rw [hbez]
      _ = m * n * (u * (v * (r1 - r2) - b) +
            v * (u * (r2 - r1) - a)) := hmul
  constructor
  · exact hDmn
  · obtain ⟨c, hc⟩ := hDmn
    have hx : x_crt = x + (m * n) * c := by linarith
    calc
      x_crt • P = (x + (m * n) * c) • P := by rw [hx]
      _ = x • P + ((m * n) * c) • P := by rw [add_smul]
      _ = x • P + c • ((m * n) • P) := by
        have hcomm : ((m * n) * c) • P = c • ((m * n) • P) := by
          rw [show (m * n) * c = c * (m * n) by ring, mul_smul]
        rw [hcomm]
      _ = x • P := by rw [hord, smul_zero, add_zero]
      _ = Q := by rw [hQ]

end PohligHellman
