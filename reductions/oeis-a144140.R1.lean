import OMAStatements.S_oeis_a144140

-- Reduction oeis-a144140.R1 of A144140: n with no prime strictly between n^(3/2) and (n+1)^(3/2).
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a144140_R1

/-- Every other positive n has a prime in that window (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧
      (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) → (n = 10 ∨ n = 20 ∨ n = 24 ∨ n = 27 ∨ n = 32 ∨ n = 65 ∨ n = 121 ∨ n = 139 ∨ n = 141 ∨
      n = 187 ∨ n = 306 ∨ n = 321 ∨ n = 348 ∨ n = 1006 ∨ n = 1051)

/-- None of the fifteen listed n has one (a finite check: squaring turns the two real bounds into
n ^ 3 < p ^ 2 < (n + 1) ^ 3, which leaves only a short run of candidates for p). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 10 ∨ n = 20 ∨ n = 24 ∨ n = 27 ∨ n = 32 ∨ n = 65 ∨ n = 121 ∨ n = 139 ∨ n = 141 ∨
      n = 187 ∨ n = 306 ∨ n = 321 ∨ n = 348 ∨ n = 1006 ∨ n = 1051) → (0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧
      (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ))

/-- Squaring is monotone on the nonnegatives, so m ^ (3 / 2) < q is exactly m ^ 3 < q ^ 2. -/
lemma rpow_lt_iff {m q : ℕ} : ((m : ℝ) ^ (3 / 2 : ℝ) < (q : ℝ)) ↔ m ^ 3 < q ^ 2 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm _
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have e1 : ((m : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = ((m ^ 3 : ℕ) : ℝ) := by
    rw [← Real.rpow_mul hm]
    push_cast
    norm_num [Real.rpow_natCast]
  have e2 : ((q : ℝ)) ^ (2 : ℝ) = ((q ^ 2 : ℕ) : ℝ) := by
    push_cast
    norm_num [Real.rpow_natCast]
  rw [← Real.rpow_lt_rpow_iff hx hq (by norm_num : (0 : ℝ) < 2), e1, e2, Nat.cast_lt]

/-- The mirror statement, for the upper bound. -/
lemma lt_rpow_iff {m q : ℕ} : ((q : ℝ) < (m : ℝ) ^ (3 / 2 : ℝ)) ↔ q ^ 2 < m ^ 3 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm _
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have e1 : ((m : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = ((m ^ 3 : ℕ) : ℝ) := by
    rw [← Real.rpow_mul hm]
    push_cast
    norm_num [Real.rpow_natCast]
  have e2 : ((q : ℝ)) ^ (2 : ℝ) = ((q ^ 2 : ℕ) : ℝ) := by
    push_cast
    norm_num [Real.rpow_natCast]
  rw [← Real.rpow_lt_rpow_iff hq hx (by norm_num : (0 : ℝ) < 2), e2, e1, Nat.cast_lt]

/-- Recasting the real window as an integer one. -/
lemma bridge {n : ℕ}
    (hsearch : ∀ p : ℕ, n ^ 3 < p ^ 2 → p ^ 2 < (n + 1) ^ 3 → ¬ p.Prime) :
    ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧
      (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  rintro ⟨p, hp, hlo, hhi⟩
  have hlo2 : n ^ 3 < p ^ 2 := rpow_lt_iff.1 hlo
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hhi
  have hhi2 : p ^ 2 < (n + 1) ^ 3 := lt_rpow_iff.1 hhi
  exact hsearch p hlo2 hhi2 hp

set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 31 < p := by nlinarith
    have h2 : p ≤ 36 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 89 < p := by nlinarith
    have h2 : p ≤ 96 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 117 < p := by nlinarith
    have h2 : p ≤ 125 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 140 < p := by nlinarith
    have h2 : p ≤ 148 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 181 < p := by nlinarith
    have h2 : p ≤ 189 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 524 < p := by nlinarith
    have h2 : p ≤ 536 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 1331 < p := by nlinarith
    have h2 : p ≤ 1347 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 1638 < p := by nlinarith
    have h2 : p ≤ 1656 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 1674 < p := by nlinarith
    have h2 : p ≤ 1692 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 2557 < p := by nlinarith
    have h2 : p ≤ 2577 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 5352 < p := by nlinarith
    have h2 : p ≤ 5379 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 5751 < p := by nlinarith
    have h2 : p ≤ 5778 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 6491 < p := by nlinarith
    have h2 : p ≤ 6519 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 31907 < p := by nlinarith
    have h2 : p ≤ 31955 := by nlinarith
    interval_cases p <;> norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hlo hhi
    have h1 : 34072 < p := by nlinarith
    have h2 : p ≤ 34121 := by nlinarith
    interval_cases p <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144140.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a144140_R1
