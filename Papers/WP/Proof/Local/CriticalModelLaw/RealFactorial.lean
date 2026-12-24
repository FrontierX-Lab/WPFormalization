import Papers.WP.Proof.Local.ParameterWindowLaw.ActualFactorial
import Papers.WP.Proof.Local.RawRootedFibre.Objects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology
namespace WP.V5.Local.CriticalModelLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial.TVProof WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.ParameterLaw WP.V5.Local.BallBorel WP.V5.Local.UniformPrimitiveProof WP.V5.RawFibre

/-- All real nonnegative displacement windows retain the same genuine
primitive cap, before any source or limiting probability is chosen. -/
theorem actual_real_window_cap (R : ℝ) (hR : 0≤R) :
    ∃M : ℕ,∀Gamma : SurfaceGroup,(primitiveConfigurationExact Gamma R).atoms.card≤M := by
  obtain ⟨M,hM⟩:=uniform_primitive_card_bound R hR
  refine ⟨M,fun Gamma=>?_⟩
  change (finite_primitiveWindow Gamma.val.group R).toFinset.card≤M
  rw [←Set.ncard_eq_toFinset_card _ (finite_primitiveWindow Gamma.val.group R)]
  exact (hM Gamma.val.group Gamma.property.1 Gamma.property.2).2

/-- TV convergence passes to true factorial measures at every original
real window, including radius zero. There is no integer-radius replacement
in this source-facing dictionary. -/
theorem actual_real_factorial_tv {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (hR : 0≤R) (j : ℕ)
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
  let _ (i : iota):=actual_expected_factorial_finite (rho i) R j
  let _:=actual_expected_factorial_finite eta R j
  obtain ⟨M,hM⟩:=actual_real_window_cap R hR
  have hcap (mu : Measure SurfaceGroup) :
      ∀ᵐq∂mu.map (fun Gamma=>primitiveConfigurationExact Gamma R),q.atoms.card≤M := by
    apply (ae_map_iff (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable
      (measurableSet_configuration_cap M)).mpr
    exact ae_of_all _ hM
  have he:=ht.const_mul (2*(M.descFactorial j:ℝ))
  simp only [mul_zero] at he
  exact squeeze_zero (fun _=>totalVariationDistance_nonneg _ _)
    (fun i=>expectedFactorial_tv_le_law_tv _ _ M (hcap (rho i)) (hcap eta) j) he

/-- EVERY bounded original test, without restricting it to the unit cube,
passes to the actual factorial integral at its original real radius. -/
theorem actual_real_factorial_integral_tendsto {iota : Type u} {l : Filter iota}
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (hR : 0≤R) (j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) l (𝓝 0))
    (f : BorelWindowTest R j) :
    Tendsto (fun i=>∫a,extendWindowTest f.val a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j) l
      (𝓝 (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)) := by
  let _ (i : iota) : IsProbabilityMeasure (rho i):=hrho i
  let _ (i : iota):=actual_expected_factorial_finite (rho i) R j
  let _:=actual_expected_factorial_finite eta R j
  obtain ⟨C,hC,hf⟩:=f.property.2
  have h:=actual_real_factorial_tv rho hrho eta R hR j ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz:=h.const_mul (2*C)
  simp only [mul_zero] at hz
  apply squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) hz
  have he:=abs_integral_sub_le_two_mul_tv
    (expectedFactorialMeasure ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (expectedFactorialMeasure (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)
    (extendWindowTest f.val) (measurable_extendWindowTest f.val f.property.1) C hC
    (fun a=>by simpa only [Real.norm_eq_abs] using
      extendWindowTest_bound f.val C hC (fun a=>by simpa only [Real.norm_eq_abs] using hf a) a)
  simpa only [Real.dist_eq] using he

/-- Exact all-bounded-test scalar identification from an actual proved
source limit; no value of an arbitrary scalar outside its proved domain is used. -/
theorem actual_real_factorial_reference_eq {iota : Type u} {l : Filter iota} [NeBot l]
    (rho : iota→Measure SurfaceGroup) (hrho : ∀i,IsProbabilityMeasure (rho i))
    (eta : Measure SurfaceGroup) [IsProbabilityMeasure eta] (R : ℝ) (hR : 0≤R) (j : ℕ)
    (ht : Tendsto (fun i=>totalVariationDistance
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R))
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R))) l (𝓝 0))
    (f : BorelWindowTest R j) (L : ℝ)
    (hL : Tendsto (fun i=>∫a,extendWindowTest f.val a∂expectedFactorialMeasure
      ((rho i).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j) l (𝓝 L)) :
    (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
      (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=L :=
  tendsto_nhds_unique (actual_real_factorial_integral_tendsto rho hrho eta R hR j ht f) hL

end WP.V5.Local.CriticalModelLaw
