import OMAStatements.S_oeis_a276069

-- Reduction oeis-a276069.R1 of A276069: even numbers with no decomposition into two primes of
-- A274987.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a276069_R1

/-- Every n outside the seventeen listed ones does have such a decomposition (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ¬ _root_.OMA.S_oeis_a276069.HasDecomposition n) →
      (n = 1 ∨ n = 2 ∨ n = 16 ∨ n = 26 ∨ n = 64 ∨ n = 97 ∨ n = 107 ∨ n = 122 ∨ n = 146 ∨
      n = 167 ∨ n = 194 ∨ n = 391 ∨ n = 451 ∨ n = 496 ∨ n = 707 ∨ n = 856 ∨ n = 958)

/-- None of the seventeen listed n does (a finite check: the two summands add to 2n, so the
smaller is at most n and determines the other). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 1 ∨ n = 2 ∨ n = 16 ∨ n = 26 ∨ n = 64 ∨ n = 97 ∨ n = 107 ∨ n = 122 ∨ n = 146 ∨
      n = 167 ∨ n = 194 ∨ n = 391 ∨ n = 451 ∨ n = 496 ∨ n = 707 ∨ n = 856 ∨ n = 958) →
    (0 < n ∧ ¬ _root_.OMA.S_oeis_a276069.HasDecomposition n)

/-- The decomposition is symmetric and the second summand is determined, so the search needs
only the smaller one. -/
lemma bridge {n : ℕ}
    (hsearch : ∀ p : ℕ, p ≤ n →
      ¬ (_root_.OMA.S_oeis_a276069.inA274987 p ∧ _root_.OMA.S_oeis_a276069.inA274987 (2 * n - p))) :
    ¬ _root_.OMA.S_oeis_a276069.HasDecomposition n := by
  rintro ⟨p, q, hp, hq, heq⟩
  rcases le_total p q with h | h
  · refine hsearch p (by omega) ⟨hp, ?_⟩
    rw [show 2 * n - p = q from by omega]
    exact hq
  · refine hsearch q (by omega) ⟨hq, ?_⟩
    rw [show 2 * n - q = p from by omega]
    exact hp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hp
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a276069.inA274987] <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276069.main := by
  intro h1 h2
  ext n
  simp only [_root_.OMA.S_oeis_a276069.ZeroIndices, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a276069_R1
