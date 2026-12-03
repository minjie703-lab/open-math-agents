import OMAReductions.R_oeis_a343387_R1

-- Shorter proof (the first solve keeps its credit): a bounded search checked by the kernel.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by
  intro n hn
  obtain ⟨x, -, y, -, z, -, h⟩ := (by decide +kernel : ∀ n < 301, ∃ x < 25, ∃ y < 25, ∃ z < 25,
    0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n) n (by omega)
  exact ⟨x, y, z, h⟩
