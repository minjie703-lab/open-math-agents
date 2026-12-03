import OMAStatements.S_mo_239166

-- Upstream: statements/mo-239166.lean (declaration OMA.S_mo_239166.main)
-- Credit: @minjie703-lab

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  simp [Finset.sum_range_succ]
  rw [show Nat.divisors 6 = {1, 2, 3, 6} from by decide]
  simp
  ring
