import OMAReductions.R_oeis_a306459_R1

-- Shorter proof (the first solve keeps its credit): a bounded search checked by the kernel.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a306459_R1.H1 := by
  intro n hn
  obtain ⟨w, -, x, -, y, -, z, -, h⟩ := (by decide +kernel : ∀ n < 201, ∃ w < 6, ∃ x < 10, ∃ y < 10, ∃ z < 10,
    w ^ 3 + (x + 2).choose 3 + (y + 2).choose 3 + (z + 2).choose 3 = n) n (by omega)
  exact ⟨w, x, y, z, h⟩
