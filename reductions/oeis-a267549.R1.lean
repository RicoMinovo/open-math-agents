import OMAStatements.S_oeis_a267549

-- Reduction oeis-a267549.R1 of A267549: primes prime(k) with (prime(k)/k)^2 at most the gap to
-- the next prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a267549_R1

/-- No prime outside the six listed ones has the property (the open core). -/
def H1 : Prop :=
  ∀ q : ℕ,
    (∃ k : ℕ, 1 ≤ k ∧ q = _root_.OMA.S_oeis_a267549.prime k ∧
      _root_.OMA.S_oeis_a267549.prime k ^ 2 / k ^ 2 ≤ _root_.OMA.S_oeis_a267549.prime (k + 1) - _root_.OMA.S_oeis_a267549.prime k) →
    (q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 23 ∨ q = 113)

/-- Each of the six listed primes does, at k = 2, 3, 4, 6, 9 and 30 (a finite check). -/
def H2 : Prop :=
  ∀ q : ℕ, (q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 23 ∨ q = 113) →
    (∃ k : ℕ, 1 ≤ k ∧ q = _root_.OMA.S_oeis_a267549.prime k ∧
      _root_.OMA.S_oeis_a267549.prime k ^ 2 / k ^ 2 ≤ _root_.OMA.S_oeis_a267549.prime (k + 1) - _root_.OMA.S_oeis_a267549.prime k)

/-- Pinning the k-th prime: the index is the number of primes below it. -/
lemma nth_eq (q i : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

lemma p2 : _root_.OMA.S_oeis_a267549.prime 2 = 3 :=
  nth_eq 3 1 (by norm_num) (by decide +kernel)

lemma p3 : _root_.OMA.S_oeis_a267549.prime 3 = 5 :=
  nth_eq 5 2 (by norm_num) (by decide +kernel)

lemma p4 : _root_.OMA.S_oeis_a267549.prime 4 = 7 :=
  nth_eq 7 3 (by norm_num) (by decide +kernel)

lemma p5 : _root_.OMA.S_oeis_a267549.prime 5 = 11 :=
  nth_eq 11 4 (by norm_num) (by decide +kernel)

lemma p6 : _root_.OMA.S_oeis_a267549.prime 6 = 13 :=
  nth_eq 13 5 (by norm_num) (by decide +kernel)

lemma p7 : _root_.OMA.S_oeis_a267549.prime 7 = 17 :=
  nth_eq 17 6 (by norm_num) (by decide +kernel)

lemma p9 : _root_.OMA.S_oeis_a267549.prime 9 = 23 :=
  nth_eq 23 8 (by norm_num) (by decide +kernel)

lemma p10 : _root_.OMA.S_oeis_a267549.prime 10 = 29 :=
  nth_eq 29 9 (by norm_num) (by decide +kernel)

lemma p30 : _root_.OMA.S_oeis_a267549.prime 30 = 113 :=
  nth_eq 113 29 (by norm_num) (by decide +kernel)

lemma p31 : _root_.OMA.S_oeis_a267549.prime 31 = 127 :=
  nth_eq 127 30 (by norm_num) (by decide +kernel)

lemma h2_true : H2 := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by norm_num, by norm_num [p2],
      by norm_num [p2, p3]⟩
  · exact ⟨3, by norm_num, by norm_num [p3],
      by norm_num [p3, p4]⟩
  · exact ⟨4, by norm_num, by norm_num [p4],
      by norm_num [p4, p5]⟩
  · exact ⟨6, by norm_num, by norm_num [p6],
      by norm_num [p6, p7]⟩
  · exact ⟨9, by norm_num, by norm_num [p9],
      by norm_num [p9, p10]⟩
  · exact ⟨30, by norm_num, by norm_num [p30],
      by norm_num [p30, p31]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267549.main := by
  intro h1 h2
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 q h, fun h => h2 q h⟩

end OMA.R_oeis_a267549_R1
