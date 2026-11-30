import OMAStatements.S_oeis_a224887

-- Reduction oeis-a224887.R1 of A224887: Honaker trios, consecutive primes p < q < r with
-- p dividing q * r + 1.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a224887_R1

/-- No prime outside 2, 3 and 61 heads such a trio (the open core). -/
def H1 : Prop :=
  ∀ p : ℕ,
    (p.Prime ∧ p ∣ _root_.OMA.S_oeis_a224887.nextPrime p *
      _root_.OMA.S_oeis_a224887.nextPrime (_root_.OMA.S_oeis_a224887.nextPrime p) + 1) →
    (p = 2 ∨ p = 3 ∨ p = 61)

/-- Each of 2, 3 and 61 does (a finite check: the next primes are 3 and 5, 5 and 7, and 67 and
71, giving 16, 36 and 4758). -/
def H2 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 61) →
    (p.Prime ∧ p ∣ _root_.OMA.S_oeis_a224887.nextPrime p *
      _root_.OMA.S_oeis_a224887.nextPrime (_root_.OMA.S_oeis_a224887.nextPrime p) + 1)

/-- Pinning down a value of the least-prime-above function: it is enough to exhibit the prime and
check that nothing between is prime. -/
lemma nextPrime_eq {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (hmin : ∀ r : ℕ, p < r → r.Prime → q ≤ r) :
    _root_.OMA.S_oeis_a224887.nextPrime p = q := by
  have h : IsLeast {s : ℕ | p < s ∧ s.Prime} q := ⟨⟨hpq, hq⟩, fun r hr => hmin r hr.1 hr.2⟩
  exact h.csInf_eq

lemma next2 : _root_.OMA.S_oeis_a224887.nextPrime 2 = 3 := by
  refine nextPrime_eq (by norm_num) (by norm_num) ?_
  intro r hr _
  omega

lemma next3 : _root_.OMA.S_oeis_a224887.nextPrime 3 = 5 := by
  refine nextPrime_eq (by norm_num) (by norm_num) ?_
  intro r hr hrp
  by_contra h
  push_neg at h
  interval_cases r <;> revert hrp <;> norm_num

lemma next5 : _root_.OMA.S_oeis_a224887.nextPrime 5 = 7 := by
  refine nextPrime_eq (by norm_num) (by norm_num) ?_
  intro r hr hrp
  by_contra h
  push_neg at h
  interval_cases r <;> revert hrp <;> norm_num

lemma next61 : _root_.OMA.S_oeis_a224887.nextPrime 61 = 67 := by
  refine nextPrime_eq (by norm_num) (by norm_num) ?_
  intro r hr hrp
  by_contra h
  push_neg at h
  interval_cases r <;> revert hrp <;> norm_num

lemma next67 : _root_.OMA.S_oeis_a224887.nextPrime 67 = 71 := by
  refine nextPrime_eq (by norm_num) (by norm_num) ?_
  intro r hr hrp
  by_contra h
  push_neg at h
  interval_cases r <;> revert hrp <;> norm_num

lemma h2_true : H2 := by
  intro p hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rw [next2, next3]
    norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [next3, next5]
    norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [next61, next67]
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224887.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 p h, fun h => h2 p h⟩

end OMA.R_oeis_a224887_R1
