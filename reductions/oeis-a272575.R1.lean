import OMAStatements.S_oeis_a272575

-- Reduction oeis-a272575.R1 of A272575: perfect powers that are a sum of two Fibonacci numbers.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a272575_R1

/-- No perfect power outside the ten listed ones is a sum of two Fibonacci numbers
(the open core). -/
def H1 : Prop :=
  ∀ m : ℕ, (_root_.OMA.S_oeis_a272575.IsPerfectPower m ∧ ∃ i j : ℕ, Nat.fib i + Nat.fib j = m) →
      (m = 1 ∨ m = 4 ∨ m = 8 ∨ m = 9 ∨ m = 16 ∨ m = 36 ∨ m = 144 ∨ m = 1000 ∨ m = 1600 ∨
      m = 14930496)

/-- Each of the ten listed numbers is both, with explicit witnesses (a finite check). -/
def H2 : Prop :=
  ∀ m : ℕ,
      (m = 1 ∨ m = 4 ∨ m = 8 ∨ m = 9 ∨ m = 16 ∨ m = 36 ∨ m = 144 ∨ m = 1000 ∨ m = 1600 ∨
      m = 14930496) →
    (_root_.OMA.S_oeis_a272575.IsPerfectPower m ∧ ∃ i j : ℕ, Nat.fib i + Nat.fib j = m)

lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨by norm_num, 1, 2, by norm_num, by norm_num⟩, 1, 0, by norm_num⟩
  · exact ⟨⟨by norm_num, 2, 2, by norm_num, by norm_num⟩, 3, 3, by norm_num⟩
  · exact ⟨⟨by norm_num, 2, 3, by norm_num, by norm_num⟩, 5, 4, by norm_num⟩
  · exact ⟨⟨by norm_num, 3, 2, by norm_num, by norm_num⟩, 6, 1, by norm_num⟩
  · exact ⟨⟨by norm_num, 4, 2, by norm_num, by norm_num⟩, 6, 6, by norm_num⟩
  · exact ⟨⟨by norm_num, 6, 2, by norm_num, by norm_num⟩, 9, 3, by norm_num⟩
  · exact ⟨⟨by norm_num, 12, 2, by norm_num, by norm_num⟩, 11, 10, by norm_num⟩
  · exact ⟨⟨by norm_num, 10, 3, by norm_num, by norm_num⟩, 16, 7, by norm_num⟩
  · exact ⟨⟨by norm_num, 40, 2, by norm_num, by norm_num⟩, 17, 4, by norm_num⟩
  · exact ⟨⟨by norm_num, 3864, 2, by norm_num, by norm_num⟩, 36, 12, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272575.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a272575_R1
