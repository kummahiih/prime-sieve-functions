import LatticeFiltration.Sieve.Stages

/-! A finite estimate for the emergence of the zeta function before pruning.
All quotients below are integer quotients. The real limit is taken in the paper. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite

/-- Count a divisor j directly if j ≤ R. Otherwise count it by its unique
    complementary divisor i / j, which must be at most R. -/
theorem divisor_pair_bound {N i R : Nat} (hi : 0 < i) (hin : i ≤ N)
    (hR : N ≤ R^2) : tau N i ≤ 2*R := by
  let F (j a : Nat) := mark j (i/a)
  have bound : tau N i ≤ S N (fun j => (if j ≤ R then 1 else 0) + S R (F j)) := by
    apply mono
    intro j hj _
    by_cases hd : j ∣ i
    · rw [hit, ite_eq_left hd]
      by_cases small : j ≤ R
      · rw [ite_eq_left small]; omega
      obtain ⟨a, ha⟩ := hd
      have ap : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hi : 0 < j*a)
      have ar : a ≤ R := by
        apply Classical.byContradiction
        intro ht
        have := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge small) (Nat.lt_of_not_ge ht)
        rw [Nat.pow_two] at hR
        omega
      have c := S_term ap ar (F j)
      have e : F j a = 1 := by simp [F, mark, ha, Nat.mul_div_cancel j ap]
      omega
    · simp [hit, hd]
  rw [split, flip N R F] at bound
  have count : S R (fun a => S N (fun j => F j a)) ≤ S R (fun _ => 1) := by
    apply mono
    intro a _ _
    unfold F
    rw [sumMark]
    split <;> omega
  rw [sumOnes] at count
  have := sumPrefix N R
  omega

/-- At stage zero the exact degree is the sum of the numbers of multiples
    and divisors, with the two copies of the vertex itself removed. -/
theorem unpruned_degree {N i : Nat} (hi : 0 < i) (hin : i ≤ N) :
    degreeAt 0 N i = N/i + tau i i - 2 := by
  have e : degreeAt 0 N i = S N (adj i) := S_congr (fun _ hj _ => uncut hi hj)
  rw [e, degree_formula hi hin, deg, tau_trim hi hin]

private theorem mul_gap (x y a b : Nat) :
    gap (x*a) (y*b) ≤ x * gap a b + b * gap x y := by
  unfold gap
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub,
    Nat.mul_comm b x, Nat.mul_comm b y]
  omega

private theorem power_gap {x y N : Nat} (hx : x ≤ N) (hy : y ≤ N) (k : Nat) :
    gap (x^(k+2)) (y^(k+2)) ≤ (k+2) * gap x y * N^k * (x+y) := by
  induction k with
  | zero =>
    have e := mul_gap x y x y
    rw [Nat.pow_two, Nat.pow_two, Nat.pow_zero, Nat.mul_one]
    have h : x * gap x y + y * gap x y = gap x y * (x+y) := by
      rw [← Nat.add_mul, Nat.mul_comm]
    rw [h] at e
    rw [Nat.mul_assoc]
    omega
  | succ k ih =>
    rw [Nat.pow_succ x (k+2), Nat.pow_succ y (k+2)]
    apply Nat.le_trans (mul_gap _ _ _ _)
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left hx (k+1)) (show x ≤ x+y by omega)
    rw [← Nat.pow_succ] at h
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul hy ih))
    apply Nat.le_of_eq
    rw [Nat.pow_succ N k]
    grind

private theorem total_degree_bound {N m : Nat} (h : N ≤ 2^m) :
    S N (fun i => degreeAt 0 N i + N/i) ≤ 3*((m+1)*N) := by
  have t : S N (tau N) = mass N N := by
    unfold tau
    rw [← flip N N hit]
    simp only [row, mass]
  have c : S N (fun i => degreeAt 0 N i + N/i) ≤
      S N (fun i => (N/i + tau N i) + N/i) := by
    apply mono
    intro i hi hin
    rw [unpruned_degree hi hin, tau_trim hi hin]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  rw [split N (fun i => N/i + tau N i) (fun i => N/i), split N (fun i => N/i) (tau N), t] at c
  have b := mass_bound N h
  unfold mass at b c
  omega

/-- Finite comparison with reciprocal powers, valid for every integer
    exponent s = k + 2. Choose R and m just large enough to meet the
    hypotheses. After division by N^s the bound tends to zero, while
    (⌊N/i⌋ / N)^s is dominated by i^(-s) and tends to it at fixed i. -/
theorem zeta_gap {N R m : Nat} (hR : N ≤ R^2) (hm : N ≤ 2^m) (k : Nat) :
    S N (fun i => gap ((degreeAt 0 N i)^(k+2)) ((N/i)^(k+2))) ≤
      3*(k+2)*(2*R+2)*(m+1)*N^(k+1) := by
  let C := (k+2)*(2*R+2)*N^k
  calc
    _ ≤ S N (fun i => C * (degreeAt 0 N i + N/i)) := by
      apply mono
      intro i hi hin
      have hd : degreeAt 0 N i ≤ N := by
        have h : degreeAt 0 N i ≤ S N (fun _ => 1) := by
          apply mono
          intro j hj _
          rw [uncut hi hj, adj]
          split <;> omega
        rwa [sumOnes] at h
      have he : gap (degreeAt 0 N i) (N/i) ≤ 2*R+2 := by
        have ht := divisor_pair_bound hi hin hR
        rw [gap, unpruned_degree hi hin, ← tau_trim hi hin]
        omega
      exact Nat.le_trans (power_gap hd (Nat.div_le_self N i) k)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)))
    _ ≤ C * (3*((m+1)*N)) := by
      rw [scale]
      exact Nat.mul_le_mul_left C (total_degree_bound hm)
    _ = _ := by
      unfold C
      rw [Nat.pow_succ]
      ac_rfl

end Sieve.Prune
