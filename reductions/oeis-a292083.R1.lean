import OMAStatements.S_oeis_a292083

-- Reduction oeis-a292083.R1 of A292083: odd k with exactly one pair of primes p, q (q < 2k)
-- satisfying k * q = 2p + 1.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a292083_R1

/-- No odd number outside the nine listed ones has exactly one such pair (the open core). -/
def H1 : Prop :=
  ∀ k : ℕ, (Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧
      k * t.2 = 2 * t.1 + 1) → (k = 3 ∨ k = 7 ∨ k = 11 ∨ k = 19 ∨ k = 23 ∨ k = 37 ∨ k = 47 ∨ k = 227 ∨ k = 313)

/-- Each of the nine listed numbers has exactly one, with the pair exhibited and uniqueness
checked over q < 2k (a finite check: q determines p through k * q = 2p + 1). -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 3 ∨ k = 7 ∨ k = 11 ∨ k = 19 ∨ k = 23 ∨ k = 37 ∨ k = 47 ∨ k = 227 ∨ k = 313) → (Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧
      k * t.2 = 2 * t.1 + 1)

set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ⟨(7, 5), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (3 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(17, 5), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (7 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(71, 13), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (11 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(47, 5), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (19 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(149, 13), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (23 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(1091, 59), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (37 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(1433, 61), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (47 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(20543, 181), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (227 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)
  · refine ⟨by norm_num, ⟨(1721, 11), ⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩⟩
    intro y hy
    obtain ⟨a, b⟩ := y
    obtain ⟨hp, hq, hlt, heq⟩ := hy
    have ha : a = (313 * b - 1) / 2 := by omega
    subst ha
    interval_cases b <;> first | (exfalso; omega) | (revert hp hq; norm_num)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292083.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 k h, fun h => h2 k h⟩

end OMA.R_oeis_a292083_R1
