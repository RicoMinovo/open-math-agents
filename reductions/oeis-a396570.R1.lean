import OMAStatements.S_oeis_a396570

-- Reduction oeis-a396570.R1 of A396570: n = 2 mod 6 that are not a sum of two distinct upper
-- twin primes.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a396570_R1

/-- Every n congruent to 2 mod 6 outside the sixteen listed ones is such a sum (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (n % 6 = 2 ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a396570.IsUpperTwinPrime a ∧ _root_.OMA.S_oeis_a396570.IsUpperTwinPrime b ∧ a ≠ b ∧
      n = a + b) →
      (n = 2 ∨ n = 8 ∨ n = 14 ∨ n = 98 ∨ n = 398 ∨ n = 404 ∨ n = 518 ∨ n = 698 ∨ n = 788 ∨
      n = 908 ∨ n = 1118 ∨ n = 1148 ∨ n = 1268 ∨ n = 1358 ∨ n = 3248 ∨ n = 4208)

/-- None of the sixteen listed numbers is such a sum (a finite check: the summands are
interchangeable, so only the smaller one needs enumerating, up to n / 2). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 2 ∨ n = 8 ∨ n = 14 ∨ n = 98 ∨ n = 398 ∨ n = 404 ∨ n = 518 ∨ n = 698 ∨ n = 788 ∨
      n = 908 ∨ n = 1118 ∨ n = 1148 ∨ n = 1268 ∨ n = 1358 ∨ n = 3248 ∨ n = 4208) →
    (n % 6 = 2 ∧ ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a396570.IsUpperTwinPrime a ∧ _root_.OMA.S_oeis_a396570.IsUpperTwinPrime b ∧ a ≠ b ∧
      n = a + b)

/-- The sum is symmetric and the second summand is determined, so the search needs only the
smaller summand. -/
lemma bridge {n : ℕ}
    (hsearch : ∀ a : ℕ, a ≤ n → 2 * a ≤ n →
      ¬ (_root_.OMA.S_oeis_a396570.IsUpperTwinPrime a ∧ _root_.OMA.S_oeis_a396570.IsUpperTwinPrime (n - a) ∧ a ≠ n - a)) :
    ¬ ∃ a b : ℕ, _root_.OMA.S_oeis_a396570.IsUpperTwinPrime a ∧ _root_.OMA.S_oeis_a396570.IsUpperTwinPrime b ∧ a ≠ b ∧
      n = a + b := by
  rintro ⟨a, b, ha, hb, hne, h⟩
  rcases le_total a b with hab | hab
  · refine hsearch a (by omega) (by omega) ⟨ha, ?_, ?_⟩
    · rw [show n - a = b from by omega]; exact hb
    · rw [show n - a = b from by omega]; exact hne
  · refine hsearch b (by omega) (by omega) ⟨hb, ?_, ?_⟩
    · rw [show n - b = a from by omega]; exact ha
    · rw [show n - b = a from by omega]; exact Ne.symm hne

set_option maxHeartbeats 8000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 1 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 4 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 7 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 49 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 199 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 202 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 259 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 349 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 394 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 454 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 559 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 574 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 634 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 679 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 1624 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro a hle htwice
    have hab : a ≤ 2104 := by omega
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a396570.IsUpperTwinPrime] <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396570.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a396570_R1
