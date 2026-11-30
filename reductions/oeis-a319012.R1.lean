import OMAStatements.S_oeis_a319012

-- Reduction oeis-a319012.R1 of A319012: n for which the sum of primes at indices n(i-1)+i is
-- a perfect square.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a319012_R1

/-- For no n other than 2 and 3 is that sum a square (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (1 ≤ n ∧ IsSquare (_root_.OMA.S_oeis_a319012.a n)) → (n = 2 ∨ n = 3)

/-- For n = 2 and n = 3 it is (a finite check: the sums are 2 + 7 = 9 and 2 + 11 + 23 = 36). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3) → (1 ≤ n ∧ IsSquare (_root_.OMA.S_oeis_a319012.a n))

/-- Pinning the i-th prime: the index is the number of primes below it. -/
lemma nth_eq (q i : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

lemma n0 : Nat.nth Nat.Prime 0 = 2 := nth_eq 2 0 (by norm_num) (by decide +kernel)
lemma n3 : Nat.nth Nat.Prime 3 = 7 := nth_eq 7 3 (by norm_num) (by decide +kernel)
lemma n4 : Nat.nth Nat.Prime 4 = 11 := nth_eq 11 4 (by norm_num) (by decide +kernel)
lemma n8 : Nat.nth Nat.Prime 8 = 23 := nth_eq 23 8 (by norm_num) (by decide +kernel)

lemma a2 : _root_.OMA.S_oeis_a319012.a 2 = 9 := by
  have e : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [_root_.OMA.S_oeis_a319012.a, e]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [n0, n3]

lemma a3 : _root_.OMA.S_oeis_a319012.a 3 = 36 := by
  have e : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp only [_root_.OMA.S_oeis_a319012.a, e]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [n0, n4, n8]

lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨by norm_num, by rw [a2]; exact ⟨3, by norm_num⟩⟩
  · exact ⟨by norm_num, by rw [a3]; exact ⟨6, by norm_num⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319012.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a319012_R1
