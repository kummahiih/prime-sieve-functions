import LatticeFiltration.Sieve.Stages

/-!
Decode a finite prefix of exact weights, scaled to integers by a common
denominator. All divisions in the correctness statement are exact. No
estimate for a finite graph or an approximation to a weight is used here.
-/
namespace Sieve.Prune.Decode

/-- At the first untreated prime the two weights use the same remaining
    mass. If b also divided R - a, it would divide a, forcing p ∣ q. -/
theorem first_failure {R a b p q : Nat} (pos : 0 < R)
    (hp : Prime p) (hq : Prime q) (lt : p < q)
    (ha : R = a * p) (hb : R = b * q) : ¬ b ∣ R - a := by
  have db : b ∣ R := ⟨q, hb⟩
  have le : a ≤ R := Nat.le_of_dvd pos ⟨p, ha⟩
  have bp := Nat.pos_of_dvd_of_pos db pos
  intro d
  obtain ⟨k, hk⟩ := (Nat.dvd_sub_iff_right le db).mp d
  have eq : q = p * k := by
    apply Nat.eq_of_mul_eq_mul_left bp
    rw [← hb, ha, hk, Nat.mul_assoc, Nat.mul_comm k]
  exact (Nat.ne_of_lt lt) (prime_dvd hp hq ⟨k, eq⟩)

/-- The trial quotient is integral exactly for a processed prime. -/
theorem test {R a b p q t : Nat} (pos : 0 < R)
    (hp : Prime p) (hq : Prime q) (lt : p < q)
    (ha : R = a * p) (hb : (if p ≤ t then R - a else R) = b * q) :
    b ∣ R - a ↔ p ≤ t := by
  split at hb
  · exact iff_of_true ⟨q, hb⟩ ‹p ≤ t›
  · exact iff_of_false (first_failure pos hp hq lt ha hb) ‹¬ p ≤ t›

/-- Return the processed list and the first two untreated primes.
    A prefix ending before a failed test gives no answer. -/
def decode (R : Nat) : List Nat → Option (List Nat × Nat × Nat)
  | a :: b :: ws =>
      if b ∣ R - a then
        (decode (R - a) (b :: ws)).map fun (ps, p, q) => (R / a :: ps, p, q)
      else some ([], R / a, R / b)
  | _ => none

/-- A witness for the weight formulas. The list of processed primes and
    the boundary primes p, q are parameters of the proof only. Entries
    after the boundary may be arbitrary. -/
inductive Prefix (p q : Nat) : Nat → List Nat → List Nat → Prop where
  | last {R a b : Nat} {ws : List Nat}
      (pos : 0 < R) (hp : Prime p) (hq : Prime q) (lt : p < q)
      (ha : R = a * p) (hb : R = b * q) :
      Prefix p q R (a :: b :: ws) []
  | step {R a b r : Nat} {ws ps : List Nat}
      (hr : Prime r) (ha : R = a * r)
      (tail : Prefix p q (R - a) (b :: ws) ps) :
      Prefix p q R (a :: b :: ws) (r :: ps)

theorem Prefix.pos {p q R : Nat} {ws ps : List Nat}
    (h : Prefix p q R ws ps) : 0 < R := by
  induction h with
  | last pos => exact pos
  | step _ _ _ ih => omega

theorem Prefix.head {p q R a : Nat} {ws ps : List Nat}
    (h : Prefix p q R (a :: ws) ps) : a ∣ R := by
  cases h with
  | last _ _ _ _ ha _ => exact ⟨_, ha⟩
  | step _ ha _ => exact ⟨_, ha⟩

/-- No cutoff or prime list is supplied to the algorithm. Its output
    recovers every processed prime, hence also the first failure index. -/
theorem correct {p q R : Nat} {ws ps : List Nat} (h : Prefix p q R ws ps) :
    decode R ws = some (ps, p, q) := by
  induction h with
  | last pos hp hq lt ha hb =>
    rw [decode, ite_eq_right (first_failure pos hp hq lt ha hb)]
    have ap := Nat.pos_of_dvd_of_pos ⟨_, ha⟩ pos
    have bp := Nat.pos_of_dvd_of_pos ⟨_, hb⟩ pos
    rw [ha, Nat.mul_div_cancel_left _ ap, ← ha, hb, Nat.mul_div_cancel_left _ bp]
  | step hr ha tail ih =>
    have pos := tail.pos
    rw [decode, ite_eq_left tail.head, ih]
    have ap := Nat.pos_of_dvd_of_pos ⟨_, ha⟩ (by omega)
    simp only [Option.map_some, ha, Nat.mul_div_cancel_left _ ap]

/-- Uniqueness follows even if the two explanations have different
    proposed numbers of processed primes. -/
theorem identifiable {p q p' q' R : Nat} {ws ps ps' : List Nat}
    (h : Prefix p q R ws ps) (h' : Prefix p' q' R ws ps') :
    ps = ps' ∧ p = p' ∧ q = q' := by
  simpa using (correct h).symm.trans (correct h')

/-- Clearing a larger common denominator preserves the model. -/
theorem Prefix.scale {p q R c : Nat} {ws ps : List Nat}
    (h : Prefix p q R ws ps) (hc : 0 < c) :
    Prefix p q (c * R) (ws.map (c * ·)) ps := by
  induction h with
  | last pos hp hq lt ha hb =>
    apply Prefix.last (Nat.mul_pos hc pos) hp hq lt
    · rw [ha, Nat.mul_assoc]
    · rw [hb, Nat.mul_assoc]
  | step hr ha _ ih =>
    rw [Nat.mul_sub] at ih
    exact Prefix.step hr (by rw [ha, Nat.mul_assoc]) ih

/-- The product of the listed primes is a valid common denominator.
    The witness need not posit any extra divisibility assumptions. -/
theorem realizable {p q : Nat} (hp : Prime p) (hq : Prime q) (lt : p < q)
    (ps : List Nat) (primes : ∀ r ∈ ps, Prime r) :
    ∃ a b ws, Prefix p q (ps.prod * (p * q)) (a :: b :: ws) ps := by
  induction ps with
  | nil =>
    simp only [List.prod_nil, Nat.one_mul]
    have pos := Nat.mul_pos (show 0 < p by have := hp.1; omega)
      (show 0 < q by have := hq.1; omega)
    exact ⟨q, p, [], Prefix.last pos hp hq lt (Nat.mul_comm _ _) rfl⟩
  | cons r ps ih =>
    have hr := primes r (by simp)
    obtain ⟨a, b, ws, h⟩ := ih (fun s hs => primes s (by simp [hs]))
    have tail := h.scale (show 0 < r - 1 by have := hr.1; omega)
    rw [Nat.sub_mul, Nat.one_mul] at tail
    rw [List.prod_cons, Nat.mul_assoc]
    exact ⟨ps.prod * (p * q), _, _, Prefix.step hr (Nat.mul_comm _ _) tail⟩

/-- Equality of normalized weights, expressed by cross multiplication,
    suffices even when the two common denominators differ. -/
theorem identifiable_scaled {p q p' q' R R' : Nat} {ws ws' ps ps' : List Nat}
    (h : Prefix p q R ws ps) (h' : Prefix p' q' R' ws' ps')
    (same : ws.map (R' * ·) = ws'.map (R * ·)) :
    ps = ps' ∧ p = p' ∧ q = q' := by
  have large := h.scale h'.pos
  rw [same, Nat.mul_comm R' R] at large
  exact identifiable large (h'.scale h.pos)

/-- If the next prime is below twice the first, the first two surviving
    integers above one are precisely the first two primes beyond t. -/
theorem first_two {t p q : Nat}
    (hp : Prime p) (hq : Prime q) (tp : t < p) (pq : p < q)
    (first : ∀ r, Prime r → t < r → p ≤ r)
    (next : ∀ r, Prime r → p < r → q ≤ r) (gap : q < 2 * p)
    {n : Nat} (hn : 1 < n) (le : n ≤ q) :
    Residual t n ↔ n = p ∨ n = q := by
  constructor
  · intro res
    have prime : Prime n := by
      apply Classical.byContradiction
      intro hc
      obtain ⟨r,j,hr,rj,e⟩ := smallFactor hn hc
      have tr : t < r := Nat.lt_of_not_ge (fun h => res r hr h ⟨j,e⟩)
      have pr := first r hr tr
      have := Nat.mul_le_mul_right r (show 2 ≤ j by have := hr.1; omega)
      rw [Nat.mul_comm j] at this
      omega
    have tn : t < n := Nat.lt_of_not_ge (fun h => res n prime h (Nat.dvd_refl _))
    have := first n prime tn
    by_cases h : p < n
    · have := next n prime h
      omega
    · omega
  · rintro (rfl | rfl) r hr rt d
    · have := prime_dvd hr hp d
      omega
    · have := prime_dvd hr hq d
      omega

-- With 2 and 3 processed the residual mass is 70. Dropping the
-- lookahead weight 10 leaves the last decision unresolved.
example : decode 210 [105, 35, 14, 10] = some ([2, 3], 5, 7) := by decide +kernel
example : decode 210 [105, 35, 14] = none := by decide +kernel
example : decode 6 [3, 2] = some ([], 2, 3) := by decide +kernel

end Sieve.Prune.Decode
