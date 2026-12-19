import Std

/-!
Arithmetic used in the comparison of expected numbers of occupied labels.
All claims are finite. The graph formulas, bounds on the removed mass,
concavity of the occupancy function and passage to limits are inputs
or separate arguments in the paper.
-/
namespace Sieve.Prune.Occupancy

/-- Raw masses use a common unit S. The old normalizer is (H+T)/S.
The multiplier on surviving tail entries is c/d. The new normalizer
is numerator H T D c d divided by d*S. -/
def numerator (H T D c d : Nat) : Nat := d*H + c*(T-D)

/-- If c/d ≤ 1 - 1/p, H/S ≥ 1 and D/S ≤ 1/p² then
G ≥ (c/d)F + 1/(2p). Here scale, head and removed are the three
cross-multiplied assumptions. -/
theorem buffer {p H T D c d S : Nat}
    (hp : 2 ≤ p) (hd : 0 < d) (scale : p*c+d ≤ p*d)
    (head : S ≤ H) (removed : p*p*D ≤ S) (part : D ≤ T) :
    (2*p)*(c*(H+T)) + d*S ≤ (2*p)*numerator H T D c d := by
  have lt : c < d := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_left p ge
    omega
  have lower : p*(c*H)+d*S ≤ p*(d*H) := by
    have hh := Nat.mul_le_mul_right H scale
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hh
    have := Nat.mul_le_mul_left d head
    omega
  have upper : (2*p)*(c*D) ≤ d*S := by
    have pp := Nat.mul_le_mul_right p hp
    calc
      _ = c*((2*p)*D) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2*p) c, Nat.mul_assoc]
      _ ≤ d*S := Nat.mul_le_mul (Nat.le_of_lt lt)
        (Nat.le_trans (Nat.mul_le_mul_right D pp) removed)
  have link : c*T = c*(T-D) + c*D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel part]
  unfold numerator
  rw [Nat.mul_add c H T, link, Nat.mul_add (2*p) (c*H), Nat.mul_add (2*p) (d*H),
      Nat.mul_add (2*p) (c*(T-D)), Nat.mul_assoc 2 p (c*H), Nat.mul_assoc 2 p (d*H)]
  omega

/-- The strict sandwich implies x/F < x/G on positive head terms and
(c/d)x/G < x/F on positive retained tail terms. -/
theorem sandwich {p H T D c d S : Nat}
    (hp : 2 ≤ p) (hd : 0 < d) (hs : 0 < S) (ht : 0 < T)
    (scale : p*c+d ≤ p*d) (head : S ≤ H)
    (removed : p*p*D ≤ S) (part : D ≤ T) :
    c*(H+T) < numerator H T D c d ∧ numerator H T D c d < d*(H+T) := by
  constructor
  · have := buffer hp hd scale head removed part
    have positive := Nat.mul_pos hd hs
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_left (2*p) ge
    omega
  · have lt : c < d := by
      apply Nat.lt_of_not_ge
      intro ge
      have := Nat.mul_le_mul_left p ge
      omega
    unfold numerator
    rw [Nat.mul_add d H T]
    have := Nat.mul_lt_mul_of_pos_right lt ht
    have := Nat.mul_le_mul_left c (Nat.sub_le T D)
    omega

/-- Old positive contribution x/F versus new contribution d*x/g
on the head and c*x/g on the retained tail, where F=H+T and g is
the new numerator. All comparisons are written without division. -/
theorem normalized {F g c d x : Nat} (hx : 0 < x)
    (between : c*F < g ∧ g < d*F) :
    (c*x)*F < x*g ∧ x*g < (d*x)*F := by
  rw [Nat.mul_comm c x, Nat.mul_assoc x c F, Nat.mul_comm d x, Nat.mul_assoc x d F]
  exact ⟨Nat.mul_lt_mul_of_pos_left between.1 hx, Nat.mul_lt_mul_of_pos_left between.2 hx⟩

/-- Cross-multiplied slope bounds add over any finite list. -/
theorem sum_bound {α : Type} (xs : List α) (f g : α → Nat) (u v : Nat)
    (bound : ∀ i ∈ xs, u*f i ≤ v*g i) :
    u*(xs.map f).sum ≤ v*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (bound i (by simp))
      (ih (fun j hj => bound j (by simp [hj])))

/-- Each pair records the magnitude of the probability change and the
magnitude of the occupancy contribution change. The two lists carry equal
positive total probability transfer. Given upper slope A/z on head gains
and lower slope B/z on tail losses with A < B, total losses exceed gains. -/
theorem strict_transfer (head tail : List (Nat × Nat)) {A B z : Nat}
    (sep : A < B) (positive : 0 < (head.map Prod.fst).sum)
    (balance : (head.map Prod.fst).sum = (tail.map Prod.fst).sum)
    (gain : ∀ i ∈ head, z*i.2 ≤ A*i.1)
    (loss : ∀ i ∈ tail, B*i.1 ≤ z*i.2) :
    (head.map Prod.snd).sum < (tail.map Prod.snd).sum := by
  have strict : z*(head.map Prod.snd).sum < z*(tail.map Prod.snd).sum := by
    calc
      _ ≤ A*(head.map Prod.fst).sum := sum_bound head Prod.snd Prod.fst z A gain
      _ < B*(head.map Prod.fst).sum := Nat.mul_lt_mul_of_pos_right sep positive
      _ = B*(tail.map Prod.fst).sum := by rw [balance]
      _ ≤ z*(tail.map Prod.snd).sum := sum_bound tail Prod.fst Prod.snd B z loss
  exact Nat.lt_of_not_ge (fun ge => (Nat.not_le_of_lt strict) (Nat.mul_le_mul_left z ge))

end Sieve.Prune.Occupancy
