import OMAStatements.S_oeis_a231903

-- Reduction oeis-a231903.R1 of A231903: even numbers that are a sum of two distinct primes
-- above 3 in exactly one way.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a231903_R1

/-- Above 62 every even number has either no such representation or at least two
(the open core of the conjecture). -/
def H1 : Prop :=
  ∀ n : ℕ, (Even n ∧ _root_.OMA.S_oeis_a231903.numReps n = 1) →
    (n = 12 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨ n = 26 ∨ n = 32 ∨ n = 38 ∨ n = 62)

/-- Each of the eight listed numbers has exactly one such representation (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 12 ∨ n = 16 ∨ n = 20 ∨ n = 22 ∨ n = 26 ∨ n = 32 ∨ n = 38 ∨ n = 62) →
    (Even n ∧ _root_.OMA.S_oeis_a231903.numReps n = 1)

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231903.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a231903_R1
