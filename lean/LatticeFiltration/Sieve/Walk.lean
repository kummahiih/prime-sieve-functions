import LatticeFiltration.Sieve.Stages

/-!
Count independent observations by enumerating ordered tuples with replacement.
In the graph application a uniformly sampled oriented edge records a step of a
stationary walker. Its source is degree-biased and its destination given the
source is uniform among the neighbors.
-/
namespace Sieve.Prune.Walk
open DivisibilityWalk.Finite
open Classical

/-- Sum over all ordered k-tuples from {1,...,N}. -/
def draws (N : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | k+1, f => S N (fun y => draws N k (fun ys => f (y :: ys)))

/-- For an indicator row, this product is one if the row accepts every draw. -/
def accepts (a : Nat → Nat) (ys : List Nat) := (ys.map a).prod

private theorem scale_draws (N k c : Nat) (f : List Nat → Nat) :
    draws N k (fun ys => c * f ys) = c * draws N k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [draws, ih, scale]

private theorem swap (N k : Nat) (f : Nat → List Nat → Nat) :
    draws N k (fun ys => S N (fun x => f x ys)) =
      S N (fun x => draws N k (f x)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [draws]
    have eq (y : Nat) :
        draws N k (fun ys => S N (fun x => f x (y :: ys))) =
        S N (fun x => draws N k (fun ys => f x (y :: ys))) :=
      ih (fun x ys => f x (y :: ys))
    simp only [eq]
    exact flip N N (fun y x => draws N k (fun ys => f x (y :: ys)))

theorem one_row (N k : Nat) (a : Nat → Nat) :
    draws N k (accepts a) = (S N a)^k := by
  induction k with
  | zero => simp [draws, accepts]
  | succ k ih =>
    rw [draws]
    have step (y : Nat) :
        draws N k (fun ys => accepts a (y :: ys)) = (S N a)^k * a y := by
      change draws N k (fun ys => a y * accepts a ys) = _
      rw [scale_draws, ih, Nat.mul_comm]
    simp only [step, scale, Nat.pow_succ]

/-- Count shared rows with multiplicity, once by tuple and once by row. -/
theorem common_rows (N k : Nat) (A : Nat → Nat → Nat) :
    draws N k (fun ys => S N (fun x => accepts (A x) ys)) =
    moment N k (fun x => S N (A x)) := by
  rw [swap N k (fun x => accepts (A x))]
  simp only [one_row, moment]

theorem common_divisors (N k : Nat) :
    draws N k (fun ys => S N (fun x => accepts (hit x) ys)) =
      S N (fun x => (N / x)^k) := by
  rw [common_rows N k hit]
  simp only [moment, row]

/-- Incoming edge tuples at a fixed destination. -/
def atLabel (N k : Nat) (A : Nat → Nat → Nat) (x : Nat) :=
  draws N k (accepts (fun y => A y x))

/-- For positive k each agreeing tuple of oriented edges is counted at a
    unique destination x, and ys lists its k sources. -/
def agree (N k : Nat) (A : Nat → Nat → Nat) :=
  draws N k (fun ys => S N (fun x => accepts (fun y => A y x) ys))

theorem at_label (N k : Nat) {A : Nat → Nat → Nat}
    (sym : ∀ i j, A i j = A j i) (x : Nat) :
    atLabel N k A x = (S N (A x))^k := by
  rw [atLabel, one_row, show (fun y => A y x) = A x from funext (fun y => sym y x)]

theorem agreement (N k : Nat) {A : Nat → Nat → Nat}
    (sym : ∀ i j, A i j = A j i) :
    agree N k A = moment N k (fun x => S N (A x)) := by
  unfold agree
  rw [swap N k (fun x => accepts (fun y => A y x))]
  exact S_congr (fun x _ _ => at_label N k sym x)

theorem hub_counts {N : Nat} (h : 2 ≤ N) (k : Nat) {A : Nat → Nat → Nat}
    (sym : ∀ i j, A i j = A j i) (hub : S N (A 1) = N-1) :
    atLabel N k A 1 = (N-1)^k ∧ 0 < (N-1)^k ∧ (N-1)^k ≤ agree N k A := by
  rw [at_label N k sym, hub, agreement N k sym]
  refine ⟨rfl, Nat.pow_pos (by omega), ?_⟩
  have t := S_term (by decide : 0 < 1) (show 1 ≤ N by omega) (fun x => (S N (A x))^k)
  rwa [hub] at t

/-- Reciprocal of the conditional probability of the hub. Uniform edge
    samples give every tuple the same mass, which cancels on conditioning. -/
def inverseHub (N k : Nat) (A : Nat → Nat → Nat) : Rat :=
  ((atLabel N k A 1 : Rat) / (agree N k A : Rat))⁻¹

/-- The assumptions allow any symmetric graph with a universal hub.
    A positive number k+1 of samples makes the common label unambiguous. -/
theorem hub_law {N : Nat} (h : 2 ≤ N) (k : Nat) {A : Nat → Nat → Nat}
    (sym : ∀ i j, A i j = A j i) (hub : S N (A 1) = N-1) :
    0 < agree N (k+1) A ∧
    inverseHub N (k+1) A =
      (moment N (k+1) (fun x => S N (A x)) : Rat) / (↑((N-1)^(k+1) : Nat) : Rat) := by
  obtain ⟨eq, pos, le⟩ := hub_counts h (k+1) sym hub
  refine ⟨Nat.lt_of_lt_of_le pos le, ?_⟩
  rw [inverseHub, eq, agreement N (k+1) sym, Rat.div_def, Rat.inv_mul_rev,
    Rat.inv_inv, Rat.div_def]

theorem stage_law {N : Nat} (h : 2 ≤ N) (k t : Nat) :
    inverseHub N (k+1) (edgeNum t) =
      (moment N (k+1) (degreeAt t N) : Rat) / (↑((N-1)^(k+1) : Nat) : Rat) := by
  have sym : ∀ i j, edgeNum t i j = edgeNum t j i := by
    intro i j
    have e : EdgeAt t i j ↔ EdgeAt t j i := by unfold EdgeAt; grind
    simp only [edgeNum, flag, e]
  have atOne : S N (edgeNum t 1) = N-1 := by
    have eq : S N (fun j => edgeNum t 1 j + mark j 1) = S N (fun _ => 1) := by
      apply S_congr
      intro j hj _
      by_cases e : j = 1
      · subst j; simp [edgeNum,flag,EdgeAt,RowAt,mark]
      have a : EdgeAt t 1 j := Or.inl ⟨rfl,by omega⟩
      simp [edgeNum,flag,a,mark,e]
    rw [split, sumMark, ite_eq_left (by omega), sumOnes] at eq
    omega
  exact (hub_law h k sym atOne).2

/-- One if all entries belong to [2,N] and have the same least prime,
    for tuples drawn from [1,N]. The value 1 has root 1, which is not prime. -/
noncomputable def sameLeast (N : Nat) (ys : List Nat) :=
  flag (∃ p, Prime p ∧ p ≤ N ∧ ∀ y ∈ ys, root y = p)

private theorem test_root (p : Nat) (ys : List Nat) :
    accepts (fun y => mark (root y) p) ys = flag (∀ y ∈ ys, root y = p) := by
  induction ys with
  | nil => simp [accepts, flag]
  | cons y ys ih =>
    change mark (root y) p * accepts (fun y => mark (root y) p) ys = _
    rw [ih]
    by_cases h : root y = p <;> simp [h, flag, mark]

private theorem shared_once (N y : Nat) (ys : List Nat) :
    sameLeast N (y :: ys) = S N (fun p =>
      flag (Prime p) * accepts (fun i => mark (root i) p) (y :: ys)) := by
  by_cases a : ∃ p, Prime p ∧ p ≤ N ∧ ∀ i ∈ y :: ys, root i = p
  · obtain ⟨p,hp,b,r⟩ := a
    have e : sameLeast N (y :: ys) = 1 := by
      rw [sameLeast,flag,ite_eq_left]
      exact ⟨p,hp,b,r⟩
    have eq := r y (by simp)
    rw [e, ← show S N (fun i => mark i p) = 1 by
      rw [sumMark, ite_eq_left ⟨by have := hp.1; omega, b⟩]]
    apply S_congr
    intro i _ _
    rw [test_root]
    by_cases hi : i = p
    · subst i; simp only [mark,flag,hp,ite_eq_left r,ite_true,Nat.one_mul,eq_self]
    have no : ¬ ∀ j ∈ y :: ys, root j = i := fun f => hi ((f y (by simp)).symm.trans eq)
    simp only [flag,mark,ite_eq_right no,ite_eq_right hi,Nat.mul_zero]
  · rw [sameLeast,flag,ite_eq_right a, ← S_zeros N]
    apply S_congr
    intro p _ b
    rw [test_root]
    by_cases hp : Prime p
    · have no : ¬ ∀ i ∈ y :: ys, root i = p := fun f => a ⟨p,hp,b,f⟩
      simp only [flag,ite_eq_right no,Nat.mul_zero]
    simp [flag,hp]

/-- Every nonempty tuple with a common least prime contributes once. -/
theorem shared_least (N k : Nat) :
    draws N (k+1) (sameLeast N) =
      S N (fun p => if Prime p then (S N (fun i => mark (root i) p))^(k+1) else 0) := by
  let f := fun p ys => flag (Prime p) * accepts (fun i => mark (root i) p) ys
  have eq : draws N (k+1) (sameLeast N) =
      draws N (k+1) (fun ys => S N (fun p => f p ys)) := by
    rw [draws,draws]
    apply S_congr
    intro y _ _
    exact congrArg (draws N k) (funext (shared_once N y))
  rw [eq,swap]
  apply S_congr
  intro p _ _
  unfold f
  rw [scale_draws,one_row]
  by_cases h : Prime p <;> simp [h,flag]

/-- Exact agreement counts for the least-prime walk: hub, tuples sharing
    a least prime, then composite destinations with two neighbors each. -/
theorem pruned_agreement {N : Nat} (h : 0 < N) (k : Nat) :
    agree N (k+1) off =
      (N-1)^(k+1) + draws N (k+1) (sameLeast N) +
      2^(k+1) * (N-1 - S N (fun i => flag (Prime i))) := by
  rw [agreement _ _ off_symm, shared_least]
  exact pruned_moment h (k+1)

/-- The reciprocal hub probability in the fully pruned experiment. -/
theorem pruned_law {N : Nat} (h : 2 ≤ N) (k : Nat) :
    inverseHub N (k+1) off =
      (↑((N-1)^(k+1) + draws N (k+1) (sameLeast N) +
        2^(k+1) * (N-1 - S N (fun i => flag (Prime i))) : Nat) : Rat) /
      (↑((N-1)^(k+1) : Nat) : Rat) := by
  have pos : 0 < N := by omega
  rw [← pruned_agreement pos k, agreement _ _ off_symm]
  exact (hub_law h k off_symm (hub_count pos)).2

end Sieve.Prune.Walk
