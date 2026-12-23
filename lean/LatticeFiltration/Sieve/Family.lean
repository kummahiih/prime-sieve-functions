import LatticeFiltration.Sieve.Prefix

/-!
Sections 3 and 4.  A finite stage is 'some r', full pruning is 'none'.
Slots are zero-based and exclude the hub.  The alphabet may, in particular,
consist of exact ratios or real-valued reports.  For a fixed tolerance
we need separation only against the stage being identified.
-/
namespace SieveRank.Family

open SieveRank.Prefix

variable {α : Type}

/-- Two legal reports, with a shared choice before b and disjoint
admissible sets from b onwards. Only the L observed slots matter. -/
def Split (A B : Nat → α → Prop) (b L : Nat) : Prop :=
  ∃ x y : Nat → α, (∀ i, i < L → A i (x i)) ∧
    (∀ i, i < L → B i (y i)) ∧
    (∀ i, i < L → i < b → B i (x i)) ∧
    (∀ i, i < L → b ≤ i → ∀ a, A i a → B i a → False)

/-- No allowed report for s also fits a distinct stage. -/
def Identifies (A : Option Nat → Nat → α → Prop) (s : Option Nat)
    (L e d : Nat) : Prop :=
  ∀ t, t ≠ s → ¬ Common (A s) (A t) L e d

/-- Number of common slots of a finite stage r and a rival stage. -/
def cutoff (r : Nat) : Option Nat → Nat
  | none => r + 1
  | some t => min r t + 1

/-- The sharp threshold against the entire family, including the endpoint.
No bound on the number of stages or the size of the alphabet is used. -/
theorem threshold (A : Option Nat → Nat → α → Prop) (r L e d : Nat)
    (model : ∀ t, t ≠ some r → Split (A (some r)) (A t) (cutoff r t) L) :
    Identifies A (some r) L e d ↔ r + 2 + 2*e + d ≤ L := by
  have pair (t : Option Nat) (ne : t ≠ some r) :
      (¬ Common (A (some r)) (A t) L e d) ↔ cutoff r t + 1 + 2*e + d ≤ L := by
    obtain ⟨x,y,hx,hy,both,apart⟩ := model t ne
    exact sharp_bands x y hx hy both apart e d
  constructor
  · intro ident
    have ne : (none : Option Nat) ≠ some r := by simp
    exact (pair none ne).mp (ident none ne)
  · intro enough t ne
    apply (pair t ne).mpr
    have le : cutoff r t ≤ r + 1 := by
      cases t with
      | none => exact Nat.le_refl _
      | some j => exact Nat.add_le_add_right (Nat.min_le_left r j) 1
    omega

/-- Any finite prefix at full pruning is compatible with a finite stage
if it has a common legal witness there. Even zero error budgets suffice. -/
theorem no_finite_endpoint (A : Option Nat → Nat → α → Prop) (L e d : Nat)
    (stable : ∃ r : Nat, ∃ x : Nat → α, ∀ i, i < L →
      A none i (x i) ∧ A (some r) i (x i)) :
    ¬ Identifies A none L e d := by
  obtain ⟨r,x,ok⟩ := stable
  intro ident
  apply ident (some r) (by simp)
  exact splice (b := L) x x (fun i hi => (ok i hi).1)
    (fun i hi => (ok i hi).2) (fun i hi _ => (ok i hi).2) (by omega)

/-- Cross multiplication at a changed rank. The inequality is tight
when the next surviving denominator is unchanged, as at the boundary. -/
theorem contraction {p n m W a b : Nat} (hn : 0 < n) (le : n ≤ m)
    (old : a * n = W) (new : b * m * p = W * (p-1)) (k : Nat) :
    p^k * b^k ≤ (p-1)^k * a^k ∧ (n = m → p^k * b^k = (p-1)^k * a^k) := by
  have eq : p * b * m = (p-1) * a * n := by
    calc
      p * b * m = b * m * p := by rw [Nat.mul_assoc, Nat.mul_comm p]
      _ = W * (p-1) := new
      _ = (p-1) * a * n := by rw [Nat.mul_assoc (p-1), old, Nat.mul_comm W]
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  constructor
  · apply Nat.pow_le_pow_left
    apply Nat.le_of_mul_le_mul_right _ hn
    exact Nat.le_trans (Nat.mul_le_mul_left (p*b) le) (Nat.le_of_eq eq)
  · intro h
    rw [← h] at eq
    rw [Nat.eq_of_mul_eq_mul_right hn eq]

end SieveRank.Family
