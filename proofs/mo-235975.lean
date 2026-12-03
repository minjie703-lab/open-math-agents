import OMAStatements.S_mo_235975

-- Upstream: statements/mo-235975.lean (declaration OMA.S_mo_235975.main)
-- Credit: @minjie703-lab

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨⟨fun ⟨ha, hb, hab⟩ => ⟨ha, div_ne_zero hb ha, fun h => hab ((div_eq_one_iff_eq ha).1 h).symm⟩,
    fun ⟨ha, hb, hab⟩ => ⟨ha, fun h => hb (by simp [h]), fun h => hab (by subst h; exact div_self ha)⟩⟩,
    fun ha => mul_div_cancel₀ b ha⟩
