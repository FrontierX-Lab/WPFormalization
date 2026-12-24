import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionUnit
/-! An intrinsic unit computed by the ratio or its first jet on the common zero locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {f g : E → ℂ}

open scoped Classical in
def direction (g : E → ℂ) (x : E) : E :=
  if h : ∃ v, fderiv ℂ g x v ≠ 0 then h.choose else 0

def value (f g : E → ℂ) (x : E) : ℂ :=
  if g x = 0 then fderiv ℂ f x (direction g x) / fderiv ℂ g x (direction g x)
  else f x / g x

omit [CompleteSpace E] in
theorem direction_ne (h : fderiv ℂ g a ≠ 0) : fderiv ℂ g a (direction g a) ≠ 0 := by
  have hn : ∃ v, fderiv ℂ g a v ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  rw [direction, dite_eq_left hn]
  exact hn.choose_spec

omit [CompleteSpace E] in
theorem value_eq {u : E → ℂ} (hg : AnalyticAt ℂ g a) (hu : AnalyticAt ℂ u a)
    (hn : g a = 0 → fderiv ℂ g a ≠ 0) (he : ∀ᶠ z in 𝓝 a, f z = g z * u z) :
    value f g a = u a := by
  rw [value]
  split
  next h =>
    rw [derivative hg hu h he, _root_.smul_apply, smul_eq_mul]
    exact mul_div_cancel_right₀ _ (direction_ne (hn h))
  next h =>
    rw [he.self_of_nhds, mul_comm]
    exact mul_div_cancel_right₀ _ h

theorem analytic_value (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ z in 𝓝 a, g z = 0 ↔ f z = 0)
    (hd : g a = 0 → fderiv ℂ g a ≠ 0 ∧ fderiv ℂ f a ≠ 0) :
    AnalyticAt ℂ (value f g) a ∧ value f g a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z = g z * value f g z := by
  by_cases h₀ : g a = 0
  · obtain ⟨hn, hm⟩ := hd h₀
    obtain ⟨u, hu, hne, he⟩ := unit hf hg h₀ hn hm (h.mono fun _ hz => hz.mp)
    have hv : value f g =ᶠ[𝓝 a] u := by
      filter_upwards [hg.eventually_analyticAt, hu.eventually_analyticAt,
        hg.fderiv.continuousAt.eventually_ne hn, he.eventually_nhds] with z h₁ h₂ h₃ h₄
      exact value_eq h₁ h₂ (fun _ => h₃) h₄
    refine ⟨hu.congr hv.symm, hv.self_of_nhds.symm ▸ hne, ?_⟩
    filter_upwards [he, hv] with z hz he'
    rw [hz, he']
  have hne := hg.continuousAt.eventually_ne h₀
  have hv : value f g =ᶠ[𝓝 a] f / g :=
    hne.mono fun z hz => by simp only [value, ite_eq_right hz, Pi.div_apply]
  refine ⟨(hf.div hg h₀).congr hv.symm, ?_, ?_⟩
  · rw [hv.self_of_nhds]
    exact div_ne_zero (mt h.self_of_nhds.mpr h₀) h₀
  filter_upwards [hv, hne] with z hz he
  rw [hz, Pi.div_apply, mul_div_cancel₀ _ he]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
