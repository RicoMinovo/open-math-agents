import OMAStatements.S_oeis_a069803

-- Reduction oeis-a069803.R1 of A069803: the smaller of two consecutive palindromic primes.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a069803_R1

/-- No prime outside the seven listed ones is followed immediately by another palindromic prime
(the open core). -/
def H1 : Prop :=
  ∀ p : ℕ,
    (p.Prime ∧ _root_.OMA.S_oeis_a069803.IsPalindrome p ∧
      ∃ q : ℕ, _root_.OMA.S_oeis_a069803.IsNextPrime p q ∧ _root_.OMA.S_oeis_a069803.IsPalindrome q) →
    (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 181 ∨ p = 787 ∨ p = 919)

/-- Each of the seven listed primes is followed immediately by another palindromic prime
(a finite check). -/
def H2 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 181 ∨ p = 787 ∨ p = 919) →
    (p.Prime ∧ _root_.OMA.S_oeis_a069803.IsPalindrome p ∧
      ∃ q : ℕ, _root_.OMA.S_oeis_a069803.IsNextPrime p q ∧ _root_.OMA.S_oeis_a069803.IsPalindrome q)

lemma h2_true : H2 := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 3, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 5, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 7, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 11, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 191, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 797, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num
  · refine ⟨by norm_num, by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome], 929, ⟨by norm_num, by norm_num, ?_⟩,
      by norm_num [_root_.OMA.S_oeis_a069803.IsPalindrome]⟩
    intro r hr1 hr2
    interval_cases r <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069803.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 p h, fun h => h2 p h⟩

end OMA.R_oeis_a069803_R1
