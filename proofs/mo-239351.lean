import OMAStatements.S_mo_239351

-- Upstream: statements/mo-239351.lean (declaration OMA.S_mo_239351.main)
-- Credit: @minjie703-lab

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have hle : ∀ n : ℕ, q^((n+1)^2) ≤ q^(n+1) := fun n =>
    pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  have hg : Summable (fun n : ℕ => q^(n+1)) :=
    (summable_geometric_of_lt_one h0 h1).comp_injective (add_left_injective 1)
  have hs : Summable (fun n : ℕ => q^((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _) hle hg
  refine ⟨hs, ?_⟩
  calc (∑' n : ℕ, q^((n+1)^2)) ≤ ∑' n : ℕ, q^(n+1) := hs.tsum_le_tsum hle hg
    _ = q/(1-q) := by
      simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
      field_simp
