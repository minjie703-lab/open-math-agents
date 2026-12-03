import OMAStatements.S_mo_239833

-- Upstream: statements/mo-239833.lean (declaration OMA.S_mo_239833.main)
-- Credit: @minjie703-lab

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have : ((a : ℝ)/(q : ℝ))*(x+q)+b = ((a : ℝ)/(q : ℝ))*x+b + (a : ℤ) := by
    field_simp; ring
  rw [this, Int.fract_add_intCast]
