import OMAStatements.S_oeis_a371561

-- Reduction oeis-a371561.R1 of A371561: numbers with multiplicative digital root 5, no digit 1,
-- and digits in ascending order.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a371561_R1

/-- No number outside the nineteen listed ones has all three properties (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a371561.IsTerm n → (n = 5 ∨ n = 35 ∨ n = 57 ∨ n = 355 ∨ n = 359 ∨ n = 557 ∨ n = 579 ∨ n = 3335 ∨
      n = 3357 ∨ n = 5579 ∨ n = 5777 ∨ n = 33557 ∨ n = 35559 ∨ n = 333555 ∨ n = 357799 ∨
      n = 557779 ∨ n = 3335779 ∨ n = 3355777 ∨ n = 33333577)

/-- Each of the nineteen listed numbers does (a finite check: the digit product reaches 5 in at
most five steps for every one of them). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 5 ∨ n = 35 ∨ n = 57 ∨ n = 355 ∨ n = 359 ∨ n = 557 ∨ n = 579 ∨ n = 3335 ∨
      n = 3357 ∨ n = 5579 ∨ n = 5777 ∨ n = 33557 ∨ n = 35559 ∨ n = 333555 ∨ n = 357799 ∨
      n = 557779 ∨ n = 3335779 ∨ n = 3355777 ∨ n = 33333577) → _root_.OMA.S_oeis_a371561.IsTerm n

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a371561.IsTerm]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, ⟨0, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨2, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨3, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨4, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨3, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨4, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨3, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨3, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨3, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨4, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨4, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨4, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨by norm_num, ⟨5, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371561.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a371561_R1
