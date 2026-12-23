import LatticeFiltration.Sieve.Correction
import LatticeFiltration.Sieve.Margin

/-!
Theorem 1A. Compare two families of acceptable reports in fixed rank
slots. No topology or probability is assumed in the coding argument.
The arithmetic specialization uses integer units for the raw ratios
and units D times finer for reports. Ranks start at zero, so b = r+1
is the first changed slot. A missing entry consumes only an erasure.
-/
namespace SieveRank.Prefix

open Classical

variable {α : Type}

noncomputable def misses (A : Nat → α → Prop) (z : Nat → Option α) :=
  count (fun i => ∃ a, z i = some a ∧ ¬ A i a)

def Common (A B : Nat → α → Prop) (L e s : Nat) : Prop :=
  ∃ z, misses A z L ≤ e ∧ misses B z L ≤ e ∧ lost z L ≤ s

private theorem within_band (P : Nat → Prop) (L lo hi : Nat)
    (bound : ∀ i, i < L → P i → lo ≤ i ∧ i < hi) :
    count P L ≤ min L hi - lo := by
  induction L with
  | zero => simp [count]
  | succ i ih =>
    have prev := ih (fun j hj => bound j (by omega))
    rw [count]
    split
    · have := bound i (by omega) ‹P i›
      omega
    · omega

/-- Use a shared witness at each of the first b slots. In the rest,
take e reports from A, erase s, then take the remaining reports from B.
The construction is valid even when L ends in the shared prefix. -/
theorem splice {A B : Nat → α → Prop} {L b e s : Nat}
    (x y : Nat → α) (ha : ∀ i, i < L → A i (x i))
    (hb : ∀ i, i < L → B i (y i))
    (both : ∀ i, i < L → i < b → B i (x i))
    (short : L ≤ b + 2*e + s) : Common A B L e s := by
  let z := hybrid x y b e s
  refine ⟨z, ?_, ?_, ?_⟩
  · unfold misses
    refine Nat.le_trans (within_band _ L (b+e+s) L ?_) (by omega)
    rintro i hi ⟨a,eq,miss⟩
    have := ha i hi
    simp only [z,hybrid] at eq
    split at eq <;> grind
  · unfold misses
    refine Nat.le_trans (within_band _ L b (b+e) ?_) (by omega)
    rintro i hi ⟨a,eq,miss⟩
    have keep := hb i hi
    have agree := both i hi
    simp only [z,hybrid] at eq
    split at eq <;> grind
  · unfold lost
    refine Nat.le_trans (within_band _ L (b+e) (b+e+s) ?_) (by omega)
    intro i hi eq
    simp only [z,hybrid] at eq
    split at eq <;> grind

private theorem budget {A B : Nat → α → Prop} {L b : Nat}
    (disjoint : ∀ i, i < L → b ≤ i → ∀ a, A i a → B i a → False)
    (z : Nat → Option α) :
    L ≤ b + misses A z L + misses B z L + lost z L := by
  unfold misses lost
  induction L with
  | zero => omega
  | succ i ih =>
    have prev := ih (fun j hj => disjoint j (by omega))
    have cover : i < b ∨ (∃ a, z i = some a ∧ ¬ A i a) ∨
        (∃ a, z i = some a ∧ ¬ B i a) ∨ z i = none := by
      by_cases h : i < b
      · exact Or.inl h
      right
      cases hz : z i with
      | none => exact Or.inr (Or.inr rfl)
      | some a =>
        by_cases ok : A i a
        · exact Or.inr (Or.inl ⟨a,rfl,disjoint i (by omega) (by omega) a ok⟩)
        · exact Or.inl ⟨a,rfl,ok⟩
    simp only [count]
    split <;> split <;> split <;> grind

/-- Pairwise decoding with arbitrary report spaces, including continuous
intervals. Only a shared witness before b and disjointness afterwards
are required, together with a legal report at every observed slot. -/
theorem sharp_bands {A B : Nat → α → Prop} {L b : Nat}
    (x y : Nat → α) (ha : ∀ i, i < L → A i (x i))
    (hb : ∀ i, i < L → B i (y i))
    (both : ∀ i, i < L → i < b → B i (x i))
    (disjoint : ∀ i, i < L → b ≤ i → ∀ a, A i a → B i a → False)
    (e s : Nat) : (¬ Common A B L e s) ↔ b+1+2*e+s ≤ L := by
  constructor
  · intro no
    apply Nat.le_of_not_gt
    intro short
    exact no (splice x y ha hb both (by omega))
  · rintro enough ⟨z,ea,eb,es⟩
    have := budget disjoint z
    omega

def Band (D h : Nat) (x : Nat → Nat) (i a : Nat) : Prop :=
  (D-h)*x i ≤ a ∧ a ≤ (D+h)*x i

private theorem center (D h : Nat) (x : Nat → Nat) (i : Nat) :
    Band D h x i (D*x i) :=
  ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-- For c=(p-1)^k, d=p^k, a contraction by c/d suffices. -/
theorem relative_sharp {x y : Nat → Nat} {b L c d h D : Nat}
    (same : ∀ i, i < L → i < b → x i = y i)
    (tail : ∀ i, i < L → b ≤ i → 0 < x i ∧ d*y i ≤ c*x i)
    (small : (d+c)*h < (d-c)*D) (e s : Nat) :
    (¬ Common (Band D h x) (Band D h y) L e s) ↔ b+1+2*e+s ≤ L := by
  refine sharp_bands (b:=b) (fun i => D*x i) (fun i => D*y i)
    (fun i _ => center D h x i) (fun i _ => center D h y i) ?_ ?_ e s
  · intro i hi early
    rw [same i hi early]
    exact center D h y i
  · rintro i hi late a ⟨lo,_⟩ ⟨_,upper⟩
    obtain ⟨pos,ratio⟩ := tail i hi late
    have := Sieve.Prune.Margin.relative_bands pos ratio small
    omega

/-- The first changed slot can be shared at or above the critical
tolerance. Supply its lower endpoint, then split the remaining slots. -/
theorem relative_boundary {x y : Nat → Nat} {b c d h D : Nat}
    (same : ∀ i, i < b → x i = y i)
    (cd : c ≤ d) (pos : 0 < d) (edge : d*y b = c*x b)
    (wide : (d-c)*D ≤ (d+c)*h) (e s : Nat) :
    Common (Band D h x) (Band D h y) (b+1+2*e+s) e s := by
  have coeff : (D-h)*d ≤ (D+h)*c := by
    rw [Nat.sub_mul,Nat.add_mul] at wide
    rw [Nat.sub_mul,Nat.add_mul,Nat.mul_comm D d,Nat.mul_comm h d,
        Nat.mul_comm D c,Nat.mul_comm h c]
    omega
  have lower : y b ≤ x b := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [edge]
    exact Nat.mul_le_mul_right _ cd
  have contact : (D-h)*x b ≤ (D+h)*y b := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (D-h)*d*x b := by rw [Nat.mul_comm (D-h) d,Nat.mul_assoc]
      _ ≤ (D+h)*c*x b := Nat.mul_le_mul_right _ coeff
      _ = d*((D+h)*y b) := by
        rw [Nat.mul_assoc,← edge,← Nat.mul_assoc,Nat.mul_comm (D+h) d,Nat.mul_assoc]
  refine splice (b:=b+1) (fun i => (D-h)*x i) (fun i => D*y i)
    (fun i _ => ⟨Nat.le_refl _,Nat.mul_le_mul_right _ (by omega)⟩)
    (fun i _ => center D h y i) ?_ (by omega)
  intro i _ hi
  by_cases eq : i = b
  · subst i
    exact ⟨Nat.mul_le_mul_left _ lower,contact⟩
  · rw [same i (by omega)]
    exact ⟨Nat.le_refl _,Nat.mul_le_mul_right _ (by omega)⟩

end SieveRank.Prefix
