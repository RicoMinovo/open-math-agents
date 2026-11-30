import OMAStatements.S_oeis_a123365

-- Reduction oeis-a123365.R1 of A123365: k with three times the number of distinct cubes mod k
-- equal to k + 2.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a123365_R1

/-- Nothing outside 1 and the primes congruent to 1 mod 6 is a term (the open core). -/
def H1 : Prop :=
  ∀ k : ℕ, (1 ≤ k ∧ 3 * _root_.OMA.S_oeis_a123365.cubes k = k + 2) →
    (k = 1 ∨ (k.Prime ∧ k % 6 = 1))

/-- 1 is a term (a finite check: the ring of residues mod 1 has a single element, so there is
exactly one cube and 3 * 1 = 1 + 2). -/
def H2 : Prop := 1 ≤ 1 ∧ 3 * _root_.OMA.S_oeis_a123365.cubes 1 = 1 + 2

/-- Every prime congruent to 1 mod 6 is a term (the infinite half, and open). -/
def H3 : Prop :=
  ∀ p : ℕ, (p.Prime ∧ p % 6 = 1) →
    (1 ≤ p ∧ 3 * _root_.OMA.S_oeis_a123365.cubes p = p + 2)

/-- Modulo 1 there is a single residue, so a single cube. -/
lemma cubes_one : _root_.OMA.S_oeis_a123365.cubes 1 = 1 := by
  have h : Set.range (fun x : ZMod 1 => x ^ 3) = {(0 : ZMod 1)} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  simp only [_root_.OMA.S_oeis_a123365.cubes, h]
  simp

lemma h2_true : H2 := by
  refine ⟨le_refl 1, ?_⟩
  rw [cubes_one]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a123365.main := by
  intro h1 h2 h3
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · exact h1 k
  · intro h
    rcases h with rfl | hp
    · exact h2
    · exact h3 k hp

end OMA.R_oeis_a123365_R1
