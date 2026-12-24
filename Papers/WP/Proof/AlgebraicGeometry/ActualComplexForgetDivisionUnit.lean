import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionCoordinates
/-! Analytic divisibility and invertibility across a smooth hypersurface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {f g : E → ℂ}

theorem divides (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h₀ : g a = 0) (hn : fderiv ℂ g a ≠ 0) (h : ∀ᶠ z in 𝓝 a, g z = 0 → f z = 0) :
    ∃ u : E → ℂ, AnalyticAt ℂ u a ∧ ∀ᶠ z in 𝓝 a, f z = g z * u z := by
  obtain ⟨T, U, v, ht, hu, ht', hu', hi, hz⟩ := rectify hg h₀ hn
  let Y (z : E) := T z - g z • v
  have hy : AnalyticAt ℂ Y a := ht.sub (hg.smul analyticAt_const)
  have hy' : Y a = a := by simp [Y, ht', h₀]
  obtain ⟨u, ha, he⟩ := divided (hf.comp_of_eq hu hu') ht hy ht' hy'
    (g := g) (v := v) (Eventually.of_forall fun z => sub_sub_cancel _ _)
  have hc := (hu.comp_of_eq hy hy').continuousAt.tendsto
  rw [Function.comp_apply, hy', hu'] at hc
  refine ⟨u, ha, ?_⟩
  filter_upwards [he, hi, hz, hc.eventually h] with z h₁ h₂ h₃ h₄
  have h₅ : f (U (Y z)) = 0 := h₄ h₃
  simpa only [Function.comp_apply, h₂, h₅, sub_zero] using h₁

omit [CompleteSpace E] in
theorem derivative {u : E → ℂ} (hg : AnalyticAt ℂ g a) (hu : AnalyticAt ℂ u a)
    (h₀ : g a = 0) (h : ∀ᶠ z in 𝓝 a, f z = g z * u z) :
    fderiv ℂ f a = u a • fderiv ℂ g a := by
  have he : f =ᶠ[𝓝 a] g * u := h
  rw [he.fderiv_eq, fderiv_mul hg.differentiableAt hu.differentiableAt, h₀, zero_smul, zero_add]

theorem unit (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h₀ : g a = 0) (hn : fderiv ℂ g a ≠ 0) (hm : fderiv ℂ f a ≠ 0)
    (h : ∀ᶠ z in 𝓝 a, g z = 0 → f z = 0) :
    ∃ u : E → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, f z = g z * u z := by
  obtain ⟨u, hu, he⟩ := divides hf hg h₀ hn h
  refine ⟨u, hu, ?_, he⟩
  intro e
  apply hm
  rw [derivative hg hu h₀ he, e, zero_smul]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
