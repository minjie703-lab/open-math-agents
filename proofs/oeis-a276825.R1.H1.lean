import OMAReductions.R_oeis_a276825_R1

-- Credit: @josusanmartin
-- Shorter proof: a bounded search checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a276825_R1.H1 := by
  intro n hn h
  obtain ⟨x, -, P, -, h⟩ := (by decide +kernel : ∀ n < 301, 1 < n → ∃ x < 7, ∃ P < 301,
    0 < x ∧ 0 < P ∧ x ^ 3 + P = n ∧ P.primeFactorsList.length ≤ 2) n (by omega) h
  exact ⟨x, P, h.1, h.2.1, h.2.2.2, h.2.2.1⟩
