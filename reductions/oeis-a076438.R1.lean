import OMAStatements.S_oeis_a076438

-- Reduction oeis-a076438.R1 of A076438: each listed k is a difference of two perfect powers in
-- exactly one way.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a076438_R1

/-- The uniqueness half: for each listed k there is at most one such pair (the open core; this is
a Pillai-type statement, and for k = 1 it is Catalan, proved by Mihailescu). -/
def H1 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142, 146, 150,
        154, 166, 170, 173} : Finset ℕ),
    ∀ p q : ℕ × ℕ,
      (_root_.OMA.S_oeis_a076438.IsPerfectPower p.1 ∧ _root_.OMA.S_oeis_a076438.IsPerfectPower p.2 ∧ p.1 = p.2 + k) →
      (_root_.OMA.S_oeis_a076438.IsPerfectPower q.1 ∧ _root_.OMA.S_oeis_a076438.IsPerfectPower q.2 ∧ q.1 = q.2 + k) → p = q

/-- The existence half: each listed k really is such a difference, with the pair exhibited
(a finite check). -/
def H2 : Prop :=
  ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142, 146, 150,
        154, 166, 170, 173} : Finset ℕ),
    ∃ p : ℕ × ℕ, _root_.OMA.S_oeis_a076438.IsPerfectPower p.1 ∧ _root_.OMA.S_oeis_a076438.IsPerfectPower p.2 ∧ p.1 = p.2 + k

lemma h2_true : H2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(9, 8), ⟨3, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(27, 25), ⟨3, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨5, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(2197, 2187), ⟨13, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(225, 196), ⟨15, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨14, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(6889, 6859), ⟨83, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨19, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(1369, 1331), ⟨37, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨11, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(484, 441), ⟨22, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨21, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(289, 243), ⟨17, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(196, 144), ⟨14, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨12, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(900, 841), ⟨30, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨29, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(243, 121), ⟨3, 5, by norm_num, by norm_num, by norm_num⟩,
      ⟨11, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(3375, 3249), ⟨15, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨57, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(29929, 29791), ⟨173, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨31, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(169, 27), ⟨13, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(7414875, 7414729), ⟨195, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨2723, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(5359375, 5359225), ⟨175, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨2315, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(12321, 12167), ⟨111, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨23, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(16807, 16641), ⟨7, 5, by norm_num, by norm_num, by norm_num⟩,
      ⟨129, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(205379, 205209), ⟨59, 3, by norm_num, by norm_num, by norm_num⟩,
      ⟨453, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨(7569, 7396), ⟨87, 2, by norm_num, by norm_num, by norm_num⟩,
      ⟨86, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076438.main := by
  intro h1 h2 k hk
  obtain ⟨p, hp⟩ := h2 k hk
  exact ⟨p, hp, fun q hq => h1 k hk q p hq hp⟩

end OMA.R_oeis_a076438_R1
