import OMAStatements.S_oeis_a393460

-- Reduction oeis-a393460.R1 of A393460: the only n at least 4 with no witness prime is 11.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393460_R1

/-- Every n at least 4 other than 11 has a witness (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (4 ≤ n ∧ ¬ ∃ p : ℕ, _root_.OMA.S_oeis_a393460.IsWitness n p) → n = 11

/-- 11 really has no witness (a finite check: a witness must be a prime below 11, and for each
of those the reversal of 11 - p is 9, 8, 6 or 4, none of them prime). -/
def H2 : Prop :=
  4 ≤ (11 : ℕ) ∧ ¬ ∃ p : ℕ, _root_.OMA.S_oeis_a393460.IsWitness (11 : ℕ) p

lemma h2_true : H2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, hp, hlt, h10, hrev⟩
  have hp2 := hp.two_le
  interval_cases p <;>
    revert hp hrev <;>
    simp only [_root_.OMA.S_oeis_a393460.reverseDigits] <;>
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393460.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · exact h1 n
  · intro h
    rw [h]
    exact h2

end OMA.R_oeis_a393460_R1
