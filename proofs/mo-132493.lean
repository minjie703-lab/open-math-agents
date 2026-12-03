import OMAStatements.S_mo_132493

-- Upstream: statements/mo-132493.lean (declaration OMA.S_mo_132493.main)
-- Credit: @minjie703-lab

open OMA.S_mo_132493 in
theorem OMA.solution : type_of% @OMA.S_mo_132493.main := by
  have hni : ¬ Isometric 1 (-1) := by
    rintro ⟨e, he⟩
    have h := congrArg QuadraticAlgebra.re (he 1 1)
    simp [lineForm] at h
    have h1 : (1 : GaussianQ).re = 1 := rfl
    rw [h1] at h
    nlinarith [sq_nonneg (e 1).re, sq_nonneg (e 1).im]
  refine ⟨QuadraticAlgebra.finrank_eq_two _ _, Module.finrank_self _, hni, ?_⟩
  rintro P ⟨c, -, hc⟩
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨e1, h1⟩ := hc 1 (hall 1)
  obtain ⟨e2, h2⟩ := hc (-1) (hall (-1))
  refine hni ⟨e1.symm.trans e2, fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [h2, ← h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
