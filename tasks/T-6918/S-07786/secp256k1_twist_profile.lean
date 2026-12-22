import Mathlib

/-!
Arithmetic and CM comparison profile for the secp256k1 quadratic twist.
This file records explicit constants, the twist-order factorization, a Lucas
primality certificate for the 220-bit factor, the trace relation, cofactor
coprimality, and the Frobenius discriminant factorization. It is not a
point-count, attack, or security proof.
-/

namespace Secp256k1TwistProfile

def p : ℕ := 115792089237316195423570985008687907853269984665640564039457584007908834671663

def n : ℕ := 115792089237316195423570985008687907852837564279074904382605163141518161494337

def trace : ℕ := p + 1 - n

def twistOrder : ℕ := 2 * p + 2 - n

def twistLargePrime : ℕ :=
  1013176677300131846900870239606035638738100997248092069256697437031

theorem three_prime : Nat.Prime 3 := by norm_num

theorem thirteen_prime : Nat.Prime 13 := by norm_num

theorem small_prime_3319 : Nat.Prime 3319 := by norm_num

theorem small_prime_22639 : Nat.Prime 22639 := by norm_num

theorem twistLargePrime_prime : Nat.Prime twistLargePrime := by
  rw [show twistLargePrime =
    1013176677300131846900870239606035638738100997248092069256697437031 by rfl]
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 241] },
    .lucas { root := 6, primeFactors := [2, 3, 19, 23, 29] },
    .lucas { root := 3, primeFactors := [2, 3, 461] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 2767] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 17, 29] },
    .lucas { root := 3, primeFactors := [2, 3, 152077, 166021, 177481] },
    .lucas { root := 2, primeFactors := [2, 3, 101] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 53] },
    .lucas { root := 3, primeFactors := [2, 3, 1213, 3499] },
    .lucas { root := 6, primeFactors := [2, 3, 409] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 89, 179, 4909] },
    .lucas { root := 2, primeFactors := [2, 23, 31] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 163] },
    .lucas { root := 2, primeFactors := [2, 3, 103, 149] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 9781, 92083] },
    .lucas { root := 2, primeFactors := [2, 5, 453934566793] },
    .lucas { root := 2, primeFactors := [2, 1427, 4539345667931] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 2346158371, 25910585072550149] },
    .lucas { root := 7, primeFactors := [2, 5, 71, 311, 132401351950596217829363773663] },
    .lucas { root := 2, primeFactors := [2, 25465723, 29235542524211150858901814862527031] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 11, 53, 1447, 26886215762884663, 1489008455352563922568011402972792902916827] }
  ])

theorem trace_eq :
    trace = 432420386565659656852420866390673177327 := by
  norm_num [trace, p, n]

theorem twistOrder_eq_trace : twistOrder = p + 1 + trace := by
  norm_num [twistOrder, trace, p, n]

theorem twistOrder_factor :
    twistOrder = 3 ^ 2 * 13 ^ 2 * 3319 * 22639 * twistLargePrime := by
  norm_num [twistOrder, twistLargePrime, p, n]

theorem twistLargePrime_bits :
    2 ^ 219 < twistLargePrime ∧ twistLargePrime < 2 ^ 220 := by
  norm_num [twistLargePrime]

theorem cofactor_coprime : Nat.Coprime n twistOrder := by
  norm_num [n, twistOrder, p]

theorem frobenius_discriminant :
    (trace : ℤ) ^ 2 - 4 * (p : ℤ) =
      -(3 ^ 3 * 79 ^ 2 * 349 ^ 2 * 2698097 ^ 2 *
        1359580455984873519493666411 ^ 2) := by
  norm_num [trace, p, n]

end Secp256k1TwistProfile
