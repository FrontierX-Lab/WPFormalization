import Papers.WP.Proof.Local.ParameterWindowLaw.Family
import Papers.WP.Proof.Local.FullWindowProjective.BallComparison
import Papers.WP.Proof.Local.PrimitiveRecovery.TV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.ParameterLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial.TVProof WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.WindowProjective WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.RawFibre

/-- Uniform original window-test bounds on the TRUE factorial measures give
factorial TV, with the exact original supported window and event tests. -/
theorem actual_factorial_tv_of_uniform_reference_real {iota : Type u} {l : Filter iota}
    (eta : iota→Measure SurfaceGroup) (heta : ∀i,IsProbabilityMeasure (eta i))
    (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta] (R : ℝ) (j : ℕ)
    (L : iota→BorelWindowTest R j→ℝ) (L0 : BorelWindowTest R j→ℝ)
    (hL : ∀i,∀f : BorelWindowTest R j,(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=L i f)
    (hL0 : ∀f : BorelWindowTest R j,(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=L0 f)
    (hparam : ∀eps : ℝ,0<eps→∀ᶠi in l,∀f : BorelWindowTest R j,
      (∀a,|f.val a|≤1)→|L i f-L0 f|≤eps) :
    Tendsto (fun i=>totalVariationDistance
      (expectedFactorialMeasure ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
      (expectedFactorialMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j))
      l (𝓝 0) := by
  let _ (i : iota) : IsProbabilityMeasure (eta i):=heta i
  let _ (i : iota) :=actual_expected_factorial_finite (eta i) R j
  let _:=actual_expected_factorial_finite theta R j
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [hparam (eps/2) (by positivity)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariationDistance_nonneg _ _)]
  apply lt_of_le_of_lt ?_ (by linarith : eps/2<eps)
  apply totalVariationDistance_le
  intro s hs
  let f : BorelWindowTest R j:=⟨windowEventTest R j s,
    windowEventTest_measurable R j s hs,1,zero_le_one,
    fun a=>by simpa only [Real.norm_eq_abs] using windowEventTest_norm_le_one R j s a⟩
  have hf : ∀a,|f.val a|≤1:=fun a=>by
    simpa only [Real.norm_eq_abs] using windowEventTest_norm_le_one R j s a
  have hei:=integral_windowEventTest R j
    (expectedFactorialMeasure ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (actual_expected_factorial_supported_window (eta i) R j) s hs
  have he0:=integral_windowEventTest R j
    (expectedFactorialMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (actual_expected_factorial_supported_window theta R j) s hs
  change (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
    ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=_ at hei
  change (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
    (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=_ at he0
  rw [←hei,←he0,hL i f hf,hL0 f hf]
  exact hi f hf

/-- The original integer-window entry for finite inversion. -/
theorem actual_factorial_tv_of_uniform_reference {iota : Type u} {l : Filter iota}
    (eta : iota→Measure SurfaceGroup) (heta : ∀i,IsProbabilityMeasure (eta i))
    (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta] (N j : ℕ)
    (L : iota→BorelWindowTest (N:ℝ) j→ℝ) (L0 : BorelWindowTest (N:ℝ) j→ℝ)
    (hL : ∀i,∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=L i f)
    (hL0 : ∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=L0 f)
    (hparam : ∀eps : ℝ,0<eps→∀ᶠi in l,∀f : BorelWindowTest (N:ℝ) j,
      (∀a,|f.val a|≤1)→|L i f-L0 f|≤eps) :
    Tendsto (fun i=>totalVariationDistance
      (expectedFactorialMeasure ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)
      (expectedFactorialMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j))
      l (𝓝 0) := by
  exact actual_factorial_tv_of_uniform_reference_real eta heta theta N j L L0 hL hL0 hparam

/-- Finite inversion for any parameter filter, using the genuine common cap
of actual primitive configurations. Only positive factorial orders are needed. -/
theorem actual_primitive_tv_of_factorial_tv {iota : Type u} {l : Filter iota}
    (eta : iota→Measure SurfaceGroup) (heta : ∀i,IsProbabilityMeasure (eta i))
    (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta] (N : ℕ)
    (hF : ∀j : ℕ,0<j→Tendsto (fun i=>totalVariationDistance
      (expectedFactorialMeasure ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)
      (expectedFactorialMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j))
      l (𝓝 0)) :
    Tendsto (fun i=>totalVariationDistance
      ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) l (𝓝 0) := by
  let _ (i : iota) : IsProbabilityMeasure (eta i):=heta i
  let _ (i : iota) : IsProbabilityMeasure
      ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))):=
    (Measure.isProbabilityMeasure_map_iff
      (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N:ℝ)).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))):=
    (Measure.isProbabilityMeasure_map_iff
      (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N:ℝ)).aemeasurable).mpr inferInstance
  obtain ⟨M,hM⟩:=exists_common_actual_primitive_cap N
  have ht : Tendsto (fun i=>∑j∈Finset.Icc 1 M,
      (j.factorial:ℝ)⁻¹*(2*(2:ℝ)^j)*totalVariationDistance
        (expectedFactorialMeasure ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)
        (expectedFactorialMeasure (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j))
      l (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 1 M)
      (fun j hj=>(hF j (Finset.mem_Icc.mp hj).1).const_mul ((j.factorial:ℝ)⁻¹*(2*(2:ℝ)^j)))
  exact squeeze_zero (fun _=>totalVariationDistance_nonneg _ _)
    (fun i=>factorial_tv_bound _ _ M (actual_primitive_law_cap (eta i) N M hM)
      (actual_primitive_law_cap theta N M hM)) ht

/-- Same actual window decoder and whole-ball metric/area, for any density
parameter filter. No representative choice or new ball-measurability field. -/
theorem actual_ball_tv_of_primitive_tv {iota : Type u} {l : Filter iota}
    (C : QuotientClassicalGeometry) (eta : iota→Measure SurfaceGroup)
    (heta : ∀i,IsProbabilityMeasure (eta i)) (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta]
    (ht : ∀N : ℕ,Tendsto (fun i=>totalVariationDistance
      ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) l (𝓝 0)) (r : ℝ≥0) :
    Tendsto (fun i=>totalVariationDistance
      (ballLaw C (unframedQuotientLaw C (eta i)) r)
      (ballLaw C (unframedQuotientLaw C theta) r)) l (𝓝 0) := by
  let _ (i : iota) : IsProbabilityMeasure (eta i):=heta i
  obtain ⟨N,hN⟩:=exists_nat_ge (4*(r:ℝ))
  simp only [unframedQuotientLaw_ballLaw]
  exact squeeze_zero (fun _=>totalVariationDistance_nonneg _ _)
    (fun i=>(ball_law_tv_le_full_window_tv C (eta i) theta N r hN).trans
      (full_window_tv_le_primitive_tv (eta i) theta N)) (ht N)

end WP.V5.Local.ParameterLaw
