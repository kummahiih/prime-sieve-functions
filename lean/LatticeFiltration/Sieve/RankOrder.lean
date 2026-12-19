import Std

/-!
For a finite set of stages and ranks, multiply all exact rooted ratios
and remaining fractions by ONE common positive denominator. The resulting
weights are natural numbers. The hub is omitted and ranks start at zero.

The graph-to-density formulas of Sections 2–3 of the paper are inputs.
A transition assumes that a subsequence of the previous residual list
survives, skipping at least the first term. No distribution or sorting
hypothesis about empirical observations is made.
-/

namespace SieveRank

/-- An increasing index map skipping index zero skips at least one entry
at every position. -/
theorem skipped (skip : Nat → Nat) (first : 0 < skip 0)
    (inc : ∀ i, skip i < skip (i+1)) (j : Nat) : j + 1 ≤ skip j := by
  induction j with
  | zero => exact first
  | succ j ih => have := inc j; omega

/-- Cross multiplication for the two consecutive stages.
Here a = W/n and b = W*(p-1)/(p*m), after common scaling. -/
theorem drop {p n m W a b : Nat} (hp : 1 < p) (hW : 0 < W)
    (le : n ≤ m) (old : a * n = W)
    (new : b * m * p = W * (p-1)) : b < a := by
  apply Nat.lt_of_not_ge
  intro h
  have lower : W * p ≤ b * m * p := by
    exact Nat.mul_le_mul_right p (old ▸ Nat.mul_le_mul h le : W ≤ b * m)
  have strict := Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hW
  omega

/-- At stage r, n lists the old unclaimed integers greater than one,
starting with p. The new list is n composed with skip. The two formulas
with W describe the old and new residual weights, while p becomes a
processed prime of weight W/p. Only ranks below L are constrained. -/
def Transition (x y : Nat → Nat) (r L : Nat) : Prop :=
  (∀ i, i < L → i < r → x i = y i) ∧
  ∃ (n skip : Nat → Nat) (W p : Nat),
    0 < W ∧ 1 < p ∧ n 0 = p ∧
    (∀ i j, i ≤ j → n i ≤ n j) ∧
    0 < skip 0 ∧ (∀ j, skip j < skip (j+1)) ∧
    (∀ j, r + j < L → x (r+j) * n j = W) ∧
    (r < L → y r * p = W) ∧
    (∀ j, r + (j+1) < L → y (r+(j+1)) * n (skip j) * p = W * (p-1))

theorem adjacent {x y : Nat → Nat} {r L i : Nat}
    (h : Transition x y r L) (hi : i < L) :
    (i ≤ r → x i = y i) ∧ (r < i → y i < x i) := by
  obtain ⟨stable,n,skip,W,p,hW,hp,start,mono,first,inc,old,atPrime,after⟩ := h
  constructor
  · intro le
    by_cases h : i < r
    · exact stable i hi h
    have eq : i = r := by omega
    subst i
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p by omega)
    have hx := old 0 (by omega)
    rw [Nat.add_zero, start] at hx
    exact hx.trans (atPrime hi).symm
  · intro gt
    obtain ⟨j,eq⟩ : ∃ j, i = r + (j+1) := ⟨i-r-1, by omega⟩
    subst i
    exact drop hp hW (mono _ _ (skipped skip first inc j))
      (old (j+1) hi) (after j hi)

/-- Stages r < t agree exactly at zero-based ranks 0 through r.
Entries at every later rank are strictly smaller at t.
The hypotheses need only cover the transitions from r to t. -/
theorem compareStages (w : Nat → Nat → Nat) {r t L i : Nat}
    (rt : r < t) (hi : i < L)
    (step : ∀ s, r ≤ s → s < t → Transition (w s) (w (s+1)) s L) :
    (i ≤ r → w r i = w t i) ∧ (r < i → w t i < w r i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    obtain ⟨keep, smaller⟩ := adjacent (step t (by omega) (by omega)) hi
    by_cases h : r = t
    · subst t
      exact ⟨keep,smaller⟩
    obtain ⟨same,lt⟩ := ih (by omega) (fun s a b => step s a (by omega))
    constructor
    · intro le
      exact (same le).trans (keep (by omega))
    · intro gt
      have := lt gt
      by_cases it : i ≤ t
      · rw [← keep it]
        exact this
      · exact Nat.lt_trans (smaller (by omega)) this

/-- For k walkers the ratios themselves are kth powers of the weights.
The common scaling factor is raised to k on both sides. -/
theorem ratio_eq_iff (w : Nat → Nat → Nat) {r t L i k : Nat}
    (rt : r < t) (hi : i < L) (hk : k ≠ 0)
    (step : ∀ s, r ≤ s → s < t → Transition (w s) (w (s+1)) s L) :
    (w r i)^k = (w t i)^k ↔ i ≤ r := by
  obtain ⟨stable, strict⟩ := compareStages w rt hi step
  constructor
  · intro eq
    by_cases h : i ≤ r
    · exact h
    · exact False.elim ((Nat.ne_of_lt
        (Nat.pow_lt_pow_left (strict (by omega)) hk)) eq.symm)
  · intro h
    rw [stable h]

end SieveRank
