import Papers.WP.Proof.Local.ParameterWindowLaw.FactorialKernel
import Papers.WP.Proof.Local.PrimitiveRecovery.WindowMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology
namespace WP.V5.Local.ParameterLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial.TVProof WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup

/-- Actual uniformly finite primitive windows: law TV really controls their
ordered-factorial TV. The common cap is constructed before all measures. -/
theorem actual_factorial_tv_of_primitive_tv_real {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) l (𝓝 0)) :
    Tendsto (fun i=>totalVariationDistance
      (expectedFactorialMeasure ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
      (expectedFactorialMeasure (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j))
      l (𝓝 0) := by
  let _ (i : iota) : IsProbabilityMeasure (rho i):=hrho i
  let _ (i : iota) : IsProbabilityMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)):=
    (Measure.isProbabilityMeasure_map_iff
      (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)):=
    (Measure.isProbabilityMeasure_map_iff
      (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance
  let _ (i : iota) :=actual_expected_factorial_finite (rho i) R j
  let _:=actual_expected_factorial_finite eta R j
  obtain ⟨M,hM⟩:=exists_common_actual_primitive_cap_real R
  have he:=ht.const_mul (2*(M.descFactorial j:ℝ))
  simp only [mul_zero] at he
  exact squeeze_zero (fun _=>totalVariationDistance_nonneg _ _)
    (fun i=>expectedFactorial_tv_le_law_tv _ _ M
      (actual_primitive_law_cap_real (rho i) R M hM) (actual_primitive_law_cap_real eta R M hM) j) he

/-- Every original unit Borel window test passes to the actual limiting
factorial measure. No moment-continuity result is assumed. -/
theorem actual_factorial_integral_tendsto_real {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) l (𝓝 0))
    (f : WindowTuple R j→ℝ) (hf : Measurable f) (hb : ∀a,‖f a‖≤1) :
    Tendsto (fun i=>∫a,extendWindowTest f a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j) l
      (𝓝 (∫a,extendWindowTest f a∂expectedFactorialMeasure
        (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)) := by
  let _ (i : iota) : IsProbabilityMeasure (rho i):=hrho i
  let _ (i : iota) :=actual_expected_factorial_finite (rho i) R j
  let _:=actual_expected_factorial_finite eta R j
  have h:=actual_factorial_tv_of_primitive_tv_real rho hrho eta R j ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz:=h.const_mul 2
  simp only [mul_zero] at hz
  apply squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) hz
  have he:=abs_integral_sub_le_two_mul_tv
    (expectedFactorialMeasure ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (expectedFactorialMeasure (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (extendWindowTest f) (measurable_extendWindowTest f hf) 1 zero_le_one
    (fun a=>by simpa only [Real.norm_eq_abs] using extendWindowTest_bound f 1 zero_le_one hb a)
  simpa only [Real.dist_eq,mul_one] using he

/-- Exact identification of a proved source scalar limit with the real
factorial measure of the actual group law. -/
theorem actual_factorial_reference_eq_real {iota : Type u} {l : Filter iota} [NeBot l]
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) l (𝓝 0))
    (f : WindowTuple R j→ℝ) (hf : Measurable f) (hb : ∀a,‖f a‖≤1)
    (L : ℝ) (hL : Tendsto (fun i=>∫a,extendWindowTest f a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j) l (𝓝 L)) :
    (∫a,extendWindowTest f a∂expectedFactorialMeasure
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=L :=
  tendsto_nhds_unique (actual_factorial_integral_tendsto_real rho hrho eta R j ht f hf hb) hL

theorem actual_factorial_tv_of_primitive_tv {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (N j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) l (𝓝 0)) :
    Tendsto (fun i=>totalVariationDistance
      (expectedFactorialMeasure ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)
      (expectedFactorialMeasure (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j))
      l (𝓝 0) :=
  actual_factorial_tv_of_primitive_tv_real rho hrho eta (N : ℝ) j ht

theorem actual_factorial_integral_tendsto {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (N j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) l (𝓝 0))
    (f : WindowTuple (N:ℝ) j→ℝ) (hf : Measurable f) (hb : ∀a,‖f a‖≤1) :
    Tendsto (fun i=>∫a,extendWindowTest f a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j) l
      (𝓝 (∫a,extendWindowTest f a∂expectedFactorialMeasure
        (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)) :=
  actual_factorial_integral_tendsto_real rho hrho eta (N : ℝ) j ht f hf hb

theorem actual_factorial_reference_eq {iota : Type u} {l : Filter iota} [NeBot l]
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (N j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) l (𝓝 0))
    (f : WindowTuple (N:ℝ) j→ℝ) (hf : Measurable f) (hb : ∀a,‖f a‖≤1)
    (L : ℝ) (hL : Tendsto (fun i=>∫a,extendWindowTest f a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j) l (𝓝 L)) :
    (∫a,extendWindowTest f a∂expectedFactorialMeasure
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=L :=
  actual_factorial_reference_eq_real rho hrho eta (N : ℝ) j ht f hf hb L hL

end WP.V5.Local.ParameterLaw
