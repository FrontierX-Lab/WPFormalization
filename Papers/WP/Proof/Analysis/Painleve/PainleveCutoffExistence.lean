import Papers.WP.Proof.Analysis.Painleve.PainleveCutoffField

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- On every finite time interval, the actual coordinate-truncated PI field
has an actual differentiable trajectory for every complex initial state.
No claim that truncation remains inactive is part of this theorem. -/
theorem exists_cutoff_trajectory (R T : ℝ≥0) (z₀ d : ℂ) (w₀ : ℂ × ℂ) :
    ∃ α : ℝ → ℂ × ℂ,
      α 0=w₀ ∧ ContinuousOn α (Icc 0 (T : ℝ)) ∧
      (∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt α (cutoffField R z₀ d t (α t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ t ∈ Icc 0 (T : ℝ), ‖α t-w₀‖≤fieldBound R T z₀ d*t := by
  let t₀ : Icc (0 : ℝ) (T : ℝ) := ⟨0,le_rfl,T.coe_nonneg⟩
  have hPL : IsPicardLindelof (cutoffField R z₀ d) t₀ w₀
      (fieldBound R T z₀ d*T) 0 (fieldBound R T z₀ d) (fieldLipschitzConstant R d) := {
    lipschitzOnWith := fun t _ => (cutoffField_lipschitz R z₀ d t).lipschitzOnWith
    continuousOn := fun w _ => (cutoffField_continuous_time R z₀ d w).continuousOn
    norm_le := fun t ht w _ => cutoffField_norm_le R T z₀ d ht w
    mul_max_le := by simp [t₀] }
  obtain ⟨α,hα₀,hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α 0=w₀ at hα₀
  refine ⟨α,hα₀,(fun t ht => (hα t ht).continuousWithinAt),hα,?_⟩
  intro t ht
  have h := (convex_Icc (0 : ℝ) (T : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hα
    (fun s hs => cutoffField_norm_le R T z₀ d hs (α s))
    (show (0 : ℝ)∈Icc 0 (T : ℝ) from ⟨le_rfl,T.coe_nonneg⟩) ht
  simpa only [hα₀,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using h

end WP.Analysis.PainleveCutoff
