import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyEndpointDensity

/-! The local endpoint result for the literal physical straight segment. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped Topology Interval

private theorem dslope_complex_id (z w : ℂ) : dslope (id : ℂ → ℂ) z w = 1 := by
  rcases eq_or_ne w z with rfl | h
  · rw [dslope_same, deriv_id]
  · rw [dslope_of_ne _ h, slope_def_module, smul_eq_mul]
    simp only [id_eq]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr h)

/-- The Cauchy transform of an analytic density on a real segment has
slower-than-pole growth at both endpoints. -/
theorem tendsto_mul_straightCauchy_at_endpoint {a b q : ℝ} (hab : a < b) (hq : q = a ∨ q = b)
    {c : ℂ} {r R : ℝ} (hBall : ∀ t ∈ Icc a b, (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R)) :
    Tendsto (fun z : ℂ => (z - (q : ℂ)) * ∫ t in Icc a b, f (t : ℂ) / ((t : ℂ) - z))
      (𝓝[{z : ℂ | z.im ≠ 0}] (q : ℂ)) (𝓝 0) := by
  have h := tendsto_mul_localCurvedActualCauchy_endpoint
    (φ := id) (U := univ) (k := (1 : ℂ)) isOpen_univ differentiableOn_id measurable_id
    hab hq (fun _ _ => mem_univ _)
    (fun t ht => hBall t (uIcc_of_le hab.le ▸ ht)) hr hfm hf
    (by norm_num [dslope_complex_id])
    (by norm_num [dslope_complex_id])
    (.of_forall fun _ _ _ => by simp [dslope_complex_id, one_mem_slitPlane])
  apply h.congr
  intro z
  simp only [id_eq, deriv_id, one_mul, intervalIntegral.integral_of_le hab.le,
    integral_Icc_eq_integral_Ioc]

end WP.Analysis
