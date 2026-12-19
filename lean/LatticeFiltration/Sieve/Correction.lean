import LatticeFiltration.Sieve.RankOrder
/-!
Correcting exact symbols in known rank slots, not sampling noise.
Zero-based indexing. The receiver sees some a for a reported value a,
or none for an erasure. Mixed ambiguity is proved in both directions.
-/
namespace SieveRank
open Classical

noncomputable def count (p : Nat → Prop) : Nat → Nat
 | 0 => 0
 | n+1 => count p n + if p n then 1 else 0

theorem band (p : Nat → Prop) (n lo hi : Nat)
    (h : ∀ i, i < n → (p i ↔ lo ≤ i ∧ i < hi)) :
    count p n = min n hi - lo := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih (fun i a => h i (by omega)), h n (by omega)]
    split <;> omega

variable {α : Type}
noncomputable def dist (x y : Nat → α) := count (fun i => x i ≠ y i)
noncomputable def bad (x : Nat → α) (z : Nat → Option α) :=
  count (fun i => z i ≠ none ∧ z i ≠ some (x i))
noncomputable def lost (z : Nat → Option α) := count (fun i => z i = none)

def Fits (x : Nat → α) (z : Nat → Option α) (L e s : Nat) : Prop :=
  bad x z L ≤ e ∧ lost z L ≤ s

theorem cover (x y : Nat → α) (z : Nat → Option α) (L : Nat) :
    dist x y L ≤ bad x z L + bad y z L + lost z L := by
  unfold dist bad lost
  induction L with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    split <;> split <;> split <;> split <;> first | omega | grind

/-- An adversarial received word. Keep x through the first e disagreements,
then erase s positions, then use y. -/
def hybrid (x y : Nat → α) (b e s i : Nat) : Option α :=
  if i < b+e then some (x i) else if i < b+e+s then none else some (y i)

/-- If two words agree exactly at slots i < b, the remaining length is
their Hamming distance. The formula includes L < b. -/
theorem distance {x y : Nat → α} {L b : Nat}
    (h : ∀ i, i < L → (x i = y i ↔ i < b)) :
    dist x y L = L - b := by
  unfold dist
  simpa using band (fun i => x i ≠ y i) L b L (by
    intro i hi
    rw [ne_eq, h i hi]
    omega)

/-- Sharp pairwise decoding threshold including both errors and erasures. -/
theorem ambiguity_iff {x y : Nat → α} {L b : Nat}
    (h : ∀ i, i < L → (x i = y i ↔ i < b)) (e s : Nat) :
    (∃ z, Fits x z L e s ∧ Fits y z L e s) ↔ L ≤ b + 2*e + s := by
  constructor
  · rintro ⟨z,⟨hx,hs⟩,hy,_⟩
    have H := cover x y z L
    rw [distance h] at H
    omega
  · intro length
    let z := hybrid x y b e s
    have he : lost z L ≤ s := by
      unfold lost
      rw [band _ _ (b+e) (b+e+s) (by
        intro i hi
        simp only [z,hybrid]
        split <;> grind)]
      omega
    have hx : bad x z L ≤ e := by
      unfold bad
      rw [band _ _ (b+e+s) L (by
        intro i hi
        have hxy := h i hi
        simp only [z,hybrid]
        split <;> grind)]
      omega
    have hy : bad y z L ≤ e := by
      unfold bad
      rw [band _ _ b (b+e) (by
        intro i hi
        have hxy := h i hi
        simp only [z,hybrid]
        split <;> grind)]
      omega
    exact ⟨z,⟨hx,he⟩,hy,he⟩

/-- For finite r < t ambiguity disappears exactly when L ≥ r+2+2e+s.
Here w is a common-denominator scaling of the ranked rooted ratios. -/
theorem sharp (w : Nat → Nat → Nat) {r t L k : Nat}
    (rt : r < t) (hk : k ≠ 0)
    (step : ∀ u, r ≤ u → u < t → Transition (w u) (w (u+1)) u L)
    (e s : Nat) :
    (¬ ∃ z, Fits (fun i => (w r i)^k) z L e s ∧
             Fits (fun i => (w t i)^k) z L e s) ↔ r+2+2*e+s ≤ L := by
  have H : ∀ i, i < L → ((w r i)^k = (w t i)^k ↔ i < r+1) := by
    intro i hi
    rw [ratio_eq_iff w rt hi hk step]
    omega
  rw [ambiguity_iff (x:=fun i => (w r i)^k) (y:=fun i => (w t i)^k) H]
  omega

end SieveRank
