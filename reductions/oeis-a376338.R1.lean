import OMAStatements.S_oeis_a376338

-- Reduction oeis-a376338.R1 of A376338: k with phi(k)/2 - 1 = phi(k+1).
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a376338_R1

/-- Nothing outside 49 and the primes of the form 4p - 1 is a term (the open core). -/
def H1 : Prop :=
  ∀ k : ℕ, _root_.OMA.S_oeis_a376338.IsTerm k →
    (k = 49 ∨ (k.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = 4 * p - 1))

/-- 49 is a term (a finite check: phi(49) = 42 and phi(50) = 20, and 42 / 2 - 1 = 20). -/
def H2 : Prop := _root_.OMA.S_oeis_a376338.IsTerm 49

/-- Every prime of the form 4p - 1 with p an odd prime is a term (the infinite half of the
conjecture, and open). -/
def H3 : Prop :=
  ∀ q : ℕ, (q.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ q = 4 * p - 1) →
    _root_.OMA.S_oeis_a376338.IsTerm q

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  refine ⟨by norm_num, ?_⟩
  have h49 : Nat.totient 49 = 42 := by decide +kernel
  have h50 : Nat.totient (49 + 1) = 20 := by decide +kernel
  rw [h49, h50]
  norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a376338.main := by
  intro h1 h2 h3
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · exact h1 k
  · intro h
    rcases h with rfl | hq
    · exact h2
    · exact h3 k hq

end OMA.R_oeis_a376338_R1
