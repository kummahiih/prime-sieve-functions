import Std

/-!
Finite arithmetic of the transfer rule for the one-parent sieve.

The j-th possible transfer changes the parent of 6j from 2 to 3. A function
F records cumulative quotas, and a transfer is made whenever F increases.
The first lemmas apply to any integer sequence with the indicated bounds.
The rational specialization uses F(j) = floor(a*j/b). No analytic assertion
about the minimizing root or its numerical enclosure is assumed as an axiom.
-/
namespace Sieve.Schedule

/-- A quota begins at zero, skips the first ticket and rises by at most one. -/
structure Quota (F : Nat → Nat) : Prop where
  zero : F 0 = 0
  first : F 1 = 0
  step : ∀ j, F j ≤ F (j+1) ∧ F (j+1) ≤ F j + 1

def move (F : Nat → Nat) (j : Nat) : Nat :=
  if F (j-1) < F j then 1 else 0

/-- Count actual transfers at indices 1 through j. -/
def moves (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => moves F j + move F (j+1)

def through (F : Nat → Nat) (N : Nat) := moves F (N / 6)

variable {F : Nat → Nat}

theorem count_moves (h : Quota F) (j : Nat) : moves F j = F j := by
  induction j with
  | zero => exact h.zero.symm
  | succ j ih =>
    rw [moves, ih, move, Nat.add_sub_cancel]
    have := h.step j
    split <;> omega

theorem skip_six (h : Quota F) : move F 1 = 0 := by
  simp [move, h.first]

/-- Every transfer uses a multiple of both primes, and 3 satisfies the
square constraint at the target itself, hence also at every later cutoff. -/
theorem valid_target (h : Quota F) {j N : Nat} (inRange : j ≤ N / 6)
    (chosen : move F j = 1) :
    2 ∣ 6*j ∧ 3 ∣ 6*j ∧ 3^2 ≤ 6*j ∧ 6*j ≤ N := by
  have large : 2 ≤ j := by
    have first := skip_six h
    have zero : move F 0 = 0 := by simp [move]
    by_cases hj : j = 0
    · subst j; omega
    by_cases hj' : j = 1
    · subst j; omega
    omega
  omega

/-- After multiplying by 100000, the interval [64085.82849, 64085.82881]
lies strictly between two consecutive multiples of 100000. Only the two
outer inequalities implied by rounding the enclosed value down are needed. -/
theorem million_floor (h : Quota F)
    (lo : 6408582849 < 100000 * (F 166666 + 1))
    (hi : 100000 * F 166666 ≤ 6408582881) :
    through F 1000000 = 64085 := by
  rw [through, count_moves h]
  change F 166666 = 64085
  omega

def quota (a b j : Nat) := a*j / b

theorem rational_quota {a b : Nat} (h : a < b) : Quota (quota a b) := by
  have hb : 0 < b := by omega
  constructor
  · simp [quota]
  · simpa [quota] using Nat.div_eq_of_lt h
  · intro j
    unfold quota
    constructor
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
    · have hlt : a*j < (a*j/b + 1)*b :=
        (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_succ, Nat.succ_mul]
      omega

theorem rational_count {a b : Nat} (h : a < b) (N : Nat) :
    through (quota a b) N = a * (N/6) / b :=
  count_moves (rational_quota h) _

/-- This is the interval assumption on 166666 times a/b, with the
denominator cleared. No approximation to a real number occurs in Lean. -/
theorem million {a b : Nat} (h : a < b)
    (lo : 6408582849 * b ≤ 100000 * (a * 166666))
    (hi : 100000 * (a * 166666) ≤ 6408582881 * b) :
    through (quota a b) 1000000 = 64085 := by
  have hb : 0 < b := by omega
  apply million_floor (rational_quota h)
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.mul_assoc 100000]
    apply Nat.lt_of_le_of_lt lo
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)) (by decide)
  · apply Nat.le_of_mul_le_mul_right _ hb
    rw [Nat.mul_assoc 100000]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) hi

end Sieve.Schedule
