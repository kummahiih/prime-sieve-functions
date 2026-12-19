import Std

/-! Integer checks for Appendix F, at N = 1000 with two walkers.

The correspondence between the counts and graph degrees, the ordering of
the degrees, and the exponential concentration argument are proved in the
paper. The calculations here use only natural numbers and the Lean kernel.
-/

namespace Sieve.FiniteInputs

/-- Sum over 1 through n. -/
def sum1 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- Number of cofactors at most t that avoid the primes dividing M. -/
def coprimeCount (M t : Nat) : Nat :=
  sum1 (fun j => if Nat.gcd j M = 1 then 1 else 0) t

/-- Count a pair of divisors once at a square. 32² exceeds the cutoff. -/
def pairSize (x d : Nat) : Nat :=
  bif Nat.beq (x % d) 0 then
    (bif Nat.ble (d*d) x then (bif Nat.beq (d*d) x then 1 else 2) else 0) else 0

/-- Unroll the small divisor sum to keep kernel reduction inexpensive. -/
def pairCount (x : Nat) : Nat :=
  let f := pairSize x
  0 + f 1  + f 2  + f 3  + f 4  + f 5  + f 6  + f 7  + f 8  +
  f 9  + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 +
  f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 +
  f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31

theorem pairCount_eq (x : Nat) : pairCount x = sum1 (pairSize x) 31 := by
  rfl

/-- The arithmetic at label 4 initially and label 5 after 2 and after 3. -/
theorem rank_inputs :
    1000 / 4 + pairCount 4 - 2 = 251 ∧
    coprimeCount 2 (1000 / 5) = 100 ∧
    coprimeCount 6 (1000 / 5) = 67 ∧
    min (251 - 100) (100 - 67) = 33 := by
  decide +kernel

/-- The squared norm computed from the full divisibility degree formula. -/
theorem squared_norm :
    sum1 (fun x => (1000 / x + pairCount x - 2)^2) 1000 = 1720474 := by
  decide +kernel

/-- j! -/
def fact : Nat → Nat
  | 0 => 1
  | j + 1 => (j + 1) * fact j

/-- Numerator of the Taylor polynomial through degree n at U/V, with
common denominator n! V^n. The constant term is separated from j ≥ 1. -/
def scaledTaylor (n U V : Nat) : Nat :=
  fact n * V^n +
    sum1 (fun j => U^j * V^(n-j) * (fact n / fact j)) n

/-- With Z = 1720474 the exponent is U/V = 262000·33²/(16Z)
and b = 67²/Z. This checks the strict integer inequality obtained by
clearing denominators in b times the first 18 Taylor terms > 80. -/
theorem taylor_certificate :
    let Z := 1720474
    let U := 262000 * 33^2
    let V := 16 * Z
    80 * Z * (fact 17 * V^17) < 67^2 * scaledTaylor 17 U V := by
  decide +kernel

end Sieve.FiniteInputs
