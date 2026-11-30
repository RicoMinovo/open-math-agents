import OMAStatements.S_oeis_a087716

-- Reduction oeis-a087716.R1 of A087716: base-2 pseudoprimes of the form j * p(i)# +/- p(k).
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a087716_R1

/-- No number outside the five listed ones is such a pseudoprime (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a087716.IsTerm n → (n = 341 ∨ n = 1387 ∨ n = 2047 ∨ n = 4681 ∨ n = 13747)

/-- Each of the five listed numbers is, with explicit i, j and q (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 341 ∨ n = 1387 ∨ n = 2047 ∨ n = 4681 ∨ n = 13747) → _root_.OMA.S_oeis_a087716.IsTerm n

/-- Pinning the i-th prime: the index is the number of primes below it. -/
lemma nth_eq (q i : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

lemma n3 : Nat.nth Nat.Prime 3 = 7 := nth_eq 7 3 (by norm_num) (by decide +kernel)
lemma n4 : Nat.nth Nat.Prime 4 = 11 := nth_eq 11 4 (by norm_num) (by decide +kernel)
lemma n5 : Nat.nth Nat.Prime 5 = 13 := nth_eq 13 5 (by norm_num) (by decide +kernel)

lemma pm7 : primorial 7 = 210 := by decide +kernel
lemma pm11 : primorial 11 = 2310 := by decide +kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 4000000 in
lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a087716.IsTerm, _root_.OMA.S_oeis_a087716.IsPsp2]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, 3, 2, 79, by norm_num,
      by norm_num [n3], by norm_num [n4], by norm_num, by norm_num [n4],
      Or.inr (by norm_num [n3, pm7])⟩
  · refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, 3, 7, 83, by norm_num,
      by norm_num [n3], by norm_num [n4], by norm_num, by norm_num [n4],
      Or.inr (by norm_num [n3, pm7])⟩
  · refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, 3, 10, 53, by norm_num,
      by norm_num [n3], by norm_num [n4], by norm_num, by norm_num [n4],
      Or.inr (by norm_num [n3, pm7])⟩
  · refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, 4, 2, 61, by norm_num,
      by norm_num [n4], by norm_num [n5], by norm_num, by norm_num [n5],
      Or.inl (by norm_num [n4, pm11])⟩
  · refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, 4, 6, 113, by norm_num,
      by norm_num [n4], by norm_num [n5], by norm_num, by norm_num [n5],
      Or.inr (by norm_num [n4, pm11])⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087716.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a087716_R1
