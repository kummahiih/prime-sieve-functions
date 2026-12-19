import Std

/-!
Quantitative tests at a processed prime or the first untreated prime.
These are finite arithmetic lemmas. Clear a common positive denominator
for the exact and reported values before applying the perturbation results.
Primality is unnecessary once p < q < 2p and the two weight formulas hold.
-/
namespace Sieve.Prune.Margin

def gap (x y : Nat) : Nat := (x-y) + (y-x)

theorem gap_mul (x y k : Nat) : gap (k*x) (k*y) = k * gap x y := by
  simp only [gap, Nat.mul_add, Nat.mul_sub]

/-- At the stopping test T=q(p-1)/p the distance to the nearest integer
times p is exactly min(q-p,2p-q), at least one. The minimum occurs at
q-2 or q-1. Since T is nonnegative it suffices to consider natural m. -/
theorem exact_margin {p q : Nat} (hp : 1 < p) (lo : p < q) (hi : q < 2*p) :
    let d := min (q-p) (2*p-q)
    1 ≤ d ∧
    (∀ m : Nat, d ≤ gap (q*(p-1)) (p*m)) ∧
    (gap (q*(p-1)) (p*(q-2)) = d ∨ gap (q*(p-1)) (p*(q-1)) = d) := by
  have pq := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
  have old : q*(p-1) = p*q-q := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q p]
  have first : p*(q-2) = p*q-p*2 := Nat.mul_sub _ _ _
  have last : p*(q-1) = p*q-p := by rw [Nat.mul_sub,Nat.mul_one]
  dsimp only
  unfold gap
  refine ⟨by omega,?_,by omega⟩
  intro m
  by_cases low : m ≤ q-2
  · have := Nat.mul_le_mul_left p low
    omega
  · have := Nat.mul_le_mul_left p (show q-1 ≤ m by omega)
    omega

/-- A scaled version of nearest-integer testing. The measured statistic
is x/y. If it is within 1/(2p) of the exact statistic A/p, then it is
within 1/(2p) of some integer exactly when p was processed. -/
theorem integral_test {p q A x y : Nat} (hp : 1 < p) (lo : p < q) (hi : q < 2*p)
    (acted : Prop) (pass : acted → A = p*q) (stop : ¬ acted → A = q*(p-1))
    (near : 2 * gap (p*x) (y*A) < y) :
    (∃ m, 2 * gap (p*x) (y*(p*m)) < y) ↔ acted := by
  constructor
  · rintro ⟨m,hm⟩
    by_cases h : acted
    · exact h
    · have hmin := exact_margin hp lo hi
      have sep : 1 ≤ gap A (p*m) := by
        rw [stop h]
        exact Nat.le_trans hmin.1 (hmin.2.1 m)
      have bound := Nat.mul_le_mul_left y sep
      rw [← gap_mul, Nat.mul_one] at bound
      unfold gap at near hm bound
      omega
  · intro h
    exact ⟨q, by rwa [← pass h]⟩

/-- If the consecutive prime values p and q are known, the two rooted
weights a,b satisfy pa=qb+a after processing p and pa=qb at the boundary.
Use a direct comparison of reported weights x,y. Errors at earlier ranks
do not enter this particular test. -/
theorem local_test {p q a b x y : Nat} (hp : 1 < p)
    (acted : Prop) (pass : acted → p*a = q*b+a) (stop : ¬ acted → p*a = q*b)
    (small : (2*p-1)*gap x a + (2*q)*gap y b < a) :
    (2*q)*y < (2*p-1)*x ↔ acted := by
  rw [← gap_mul,← gap_mul] at small
  have h : (2*p-1)*a + a = 2*(p*a) := by
    calc
      _ = (2*p-1+1)*a := by rw [Nat.add_mul,Nat.one_mul]
      _ = 2*(p*a) := by rw [show 2*p-1+1 = 2*p by omega,Nat.mul_assoc]
  have j : (2*q)*b = 2*(q*b) := Nat.mul_assoc _ _ _
  unfold gap at small
  by_cases hAct : acted
  · have := pass hAct
    exact iff_of_true (by omega) hAct
  · have := stop hAct
    exact iff_of_false (by omega) hAct

/-- The gap between two exact predictions gives a sharp midpoint rule for
an ordered scalar observation in common units. The lower prediction
corresponds to processing p. The same proof applies to kth powers. -/
theorem midpoint {low high actual reported : Nat} (ordered : low < high)
    (acted : Prop) (pass : acted → actual = low) (stop : ¬ acted → actual = high)
    (small : 2 * gap reported actual < high - low) :
    2 * reported < low + high ↔ acted := by
  unfold gap at small
  by_cases h : acted
  · have := pass h
    exact iff_of_true (by omega) h
  · have := stop h
    exact iff_of_false (by omega) h

/-- If the remaining fraction R is known exactly, only one observed rooted
weight y approximating the next weight b is needed. The hypotheses say
that the current exact weight a is R/p and the change in b is a/q. -/
theorem known_mass {q R a b y : Nat}
    (acted : Prop) (pass : acted → R = q*b + a) (stop : ¬ acted → R = q*b)
    (small : 2*q*gap y b < a) :
    2*(q*y) + a < 2*R ↔ acted := by
  rw [Nat.mul_assoc,← gap_mul] at small
  unfold gap at small
  by_cases h : acted
  · have := pass h
    exact iff_of_true (by omega) h
  · have := stop h
    exact iff_of_false (by omega) h

/-- With model primes known, the only possible exact test values A/p
are q and q-q/p. Thresholding midway tolerates error below q/(2p) in
the statistic x/y. This is a different test from nearest-integer rounding. -/
theorem statistic_midpoint {p q A x y : Nat} (hp : 1 < p)
    (acted : Prop) (pass : acted → A = p*q) (stop : ¬ acted → A = q*(p-1))
    (near : 2 * gap (p*x) (y*A) < q*y) :
    2 * (y*(p*q)) < 2 * (p*x) + q*y ↔ acted := by
  unfold gap at near
  by_cases h : acted
  · rw [pass h] at near
    exact iff_of_true (by omega) h
  · have eq : y*A + q*y = y*(p*q) := by
      rw [stop h, Nat.mul_comm q y, ← Nat.mul_add, Nat.mul_comm p q]
      have : q*(p-1) + q = q*p := by
        calc
          _ = q*(p-1+1) := by rw [Nat.mul_add,Nat.mul_one]
          _ = q*p := by rw [show p-1+1 = p by omega]
      rw [this]
    exact iff_of_false (by omega) h

/-- Two predictions x and y, with y/x at most c/d, have disjoint
relative-error bands of radius h/D when h/D < (d-c)/(d+c).
Use c=(p-1)^k and d=p^k for the first changed probability ratio. -/
theorem relative_bands {x y c d h D : Nat} (hx : 0 < x)
    (ratio : d*y ≤ c*x)
    (small : (d+c)*h < (d-c)*D) :
    (D+h)*y < (D-h)*x := by
  have coeff : (D+h)*c < (D-h)*d := by
    rw [Nat.add_mul, Nat.sub_mul] at small
    rw [Nat.add_mul, Nat.sub_mul, Nat.mul_comm D c, Nat.mul_comm h c,
      Nat.mul_comm D d, Nat.mul_comm h d]
    omega
  have total : d*((D+h)*y) < d*((D-h)*x) := by
    calc
      _ = (D+h)*(d*y) := by rw [← Nat.mul_assoc,Nat.mul_comm d,Nat.mul_assoc]
      _ ≤ (D+h)*(c*x) := Nat.mul_le_mul_left _ ratio
      _ = (D+h)*c*x := (Nat.mul_assoc _ _ _).symm
      _ < (D-h)*d*x := Nat.mul_lt_mul_of_pos_right coeff hx
      _ = d*((D-h)*x) := by rw [Nat.mul_comm (D-h) d,Nat.mul_assoc]
  exact Nat.lt_of_not_ge (fun ge => (Nat.not_le_of_lt total) (Nat.mul_le_mul_left d ge))

end Sieve.Prune.Margin
