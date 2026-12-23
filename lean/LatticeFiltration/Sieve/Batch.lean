import LatticeFiltration.Sieve.Margin

/-!
Sections E.1 and E.4. Use one common positive scale for the average of
the distinct counts, the true mean, the candidate means and the gap.
The outcome masses have their own common denominator. Neither the
number of batches nor the number of candidates enters the pointwise
loss bound. The variance and the size of the gaps are separate inputs.
-/

namespace Sieve.Prune.Batch

open Sieve.Prune.Margin (gap)

/-- For distinct labels of masses a/S and b/S, the probability of missing
both in L independent draws is at most the product of the two individual
miss probabilities. Clear the common denominator S^(2L). The arithmetic
also holds with truncated subtraction when the masses are infeasible. -/
theorem miss_pair (S a b L : Nat) :
    (S - (a+b))^L * S^L ≤ (S-a)^L * (S-b)^L := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.sub_mul, Nat.add_mul, Nat.mul_sub, Nat.sub_mul]
  have h := Nat.mul_le_mul_right b (Nat.sub_le S a)
  rw [Nat.mul_comm S b] at h
  omega

/-- Search the candidates 0 through J in order. Keep the earlier
candidate unless the next one is strictly closer. -/
def estimate (m : Nat → Nat) (y : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let i := estimate m y j
    if gap y (m i) ≤ gap y (m (j+1)) then i else j+1

/-- The selected candidate is the smallest minimizer of distance. -/
theorem nearest (m : Nat → Nat) (y J : Nat) :
    estimate m y J ≤ J ∧
    ∀ i, i ≤ J →
      gap y (m (estimate m y J)) ≤ gap y (m i) ∧
      (gap y (m (estimate m y J)) = gap y (m i) → estimate m y J ≤ i) := by
  induction J with
  | zero =>
    simp only [estimate]
    refine ⟨by omega, ?_⟩
    intro i hi
    have eq : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨hj, best⟩ := ih
    simp only [estimate]
    split
    · refine ⟨by omega, ?_⟩
      intro i hi
      by_cases h : i ≤ j
      · exact best i h
      · have eq : i = j+1 := by omega
        subst i
        exact ⟨by assumption, fun _ => by omega⟩
    · refine ⟨by omega, ?_⟩
      intro i hi
      by_cases h : i ≤ j
      · have := (best i h).1
        exact ⟨by omega, fun _ => by omega⟩
      · have eq : i = j+1 := by omega
        subst i
        exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- The target s has gap at least h to each existing neighbor. A stage
after the last candidate (including full pruning) has target J and may
have a true mean u strictly below the last candidate mean. -/
def LocalGap (m : Nat → Nat) (J s u h : Nat) : Prop :=
  s ≤ J ∧ 0 < h ∧
  (∀ i j, i ≤ j → j ≤ J → m j ≤ m i) ∧
  u ≤ m s ∧ (s < J → u = m s) ∧
  (0 < s → m s + h ≤ m (s-1)) ∧
  (s < J → m (s+1) + h ≤ m s)

/-- One deviation suffices for all competitors. At the final target,
only an upward deviation can cause a mistake. -/
theorem deviation {m : Nat → Nat} {J s u h y : Nat}
    (model : LocalGap m J s u h) (wrong : estimate m y J ≠ s) :
    h ≤ 2 * gap y u ∧ (s = J → 2*u + h ≤ 2*y) := by
  obtain ⟨hs, hp, order, bound, actual, left, right⟩ := model
  obtain ⟨he, best⟩ := nearest m y J
  have cmp := (best s hs).1
  unfold gap at cmp ⊢
  by_cases earlier : estimate m y J < s
  · have := order (estimate m y J) (s-1) (by omega) (by omega)
    have := left (by omega)
    omega
  · have := order (s+1) (estimate m y J) (by omega) he
    have := right (by omega)
    have := actual (by omega)
    omega

/-- Each pair is a scaled average and its nonnegative integer mass. -/
def errorMass (m : Nat → Nat) (J s : Nat) (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun x => if estimate m x.1 J = s then 0 else x.2)).sum

def squareMass (u : Nat) (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun x => (gap x.1 u)^2 * x.2)).sum

/-- A finite weighted Chebyshev bound with no factor for the number
of tests. Dividing by total mass and h² gives the error probability
bound. No independence or moment estimate is built into this lemma. -/
theorem risk {m : Nat → Nat} {J s u h : Nat} (model : LocalGap m J s u h)
    (xs : List (Nat × Nat)) :
    h^2 * errorMass m J s xs ≤ 4 * squareMass u xs := by
  unfold errorMass squareMass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    split
    · simp
    · rename_i wrong
      have sq := Nat.pow_le_pow_left (deviation model wrong).1 2
      rw [Nat.mul_pow] at sq
      rw [← Nat.mul_assoc 4]
      exact Nat.mul_le_mul_right x.2 sq

end Sieve.Prune.Batch
