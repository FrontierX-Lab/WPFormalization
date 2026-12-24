import Papers.WP.Proof.Spectral.Huang.AmbientCuspParameterEndpoint.Source

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.AmbientCuspCharacterization
open WP WP.External CriticalCountProof CriticalMeanProof
open WP.V5.Task2.CriticalMoving PhysicalEnergy PhysicalFamily PositiveDensityLimit
open Set MeasureTheory Filter
open scoped _root_.Topology CompactlySupported

/-- Original Omega-infinity spectral characterization, retaining energy
zero and multiplier endpoint a. This is a produced output specification,
never a normal source field. -/
def CuspCharacterization {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
 (nu:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy):Prop:=
 ∀(b:HuangBump)(L testBound:ℝ),1≤L→0≤testBound→
   (∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)→
   ∀psi:MultiplierTest,
   Tendsto (fun Q:ℕ=>WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional M
     (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation
       (huangMultiplierA b) (testQuotient psi) (Q+1))) (((Q+1:ℕ):ℝ)*L))
     atTop (𝓝 (∫E:ActualOperator.LowEnergy,psi (energyToAboveOne b E) ∂nu.toMeasure))

/-- The critical Omega characterization ALONE separates physical Radon
measures. Neither a law nor a no-zero-atom assertion is assumed. -/
theorem cusp_characterization_unique
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)(b:HuangBump)
 (nu mu:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:CuspCharacterization M nu)(hmu:CuspCharacterization M mu):nu=mu:=by
 obtain ⟨L,testBound,hL,hTestBound,_ha,hTest⟩:=actual_bump_tests b
 let emb:=energyToAboveOne_isClosedEmbedding b
 let : LocallyCompactSpace AboveOne:=isOpen_Ioi.locallyCompactSpace
 have hfinite (rho:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy):
     IsLocallyFiniteMeasure (rho.toMeasure.map (energyToAboveOne b)):=by
   let : IsLocallyFiniteMeasure rho.toMeasure:=rho.locallyFinite
   let : IsFiniteMeasureOnCompacts (rho.toMeasure.map (energyToAboveOne b)):=by
     refine ⟨fun K hK=>?_⟩
     rw [Measure.map_apply emb.continuous.measurable hK.isClosed.measurableSet]
     exact (emb.isCompact_preimage hK).measure_lt_top
   infer_instance
 apply radon_measure_ext
 apply emb.measurableEmbedding.map_injective
 let : IsLocallyFiniteMeasure (nu.toMeasure.map (energyToAboveOne b)):=hfinite nu
 let : IsLocallyFiniteMeasure (mu.toMeasure.map (energyToAboveOne b)):=hfinite mu
 apply WP.V5.Spectral.PositiveDensityRadon.locally_finite_measure_eq_of_multiplier_tests
 intro psi
 rw [emb.measurableEmbedding.integral_map,emb.measurableEmbedding.integral_map]
 exact tendsto_nhds_unique (hnu b L testBound hL hTestBound hTest psi)
   (hmu b L testBound hL hTestBound hTest psi)
end WP.V5.Spectral.AmbientCuspCharacterization
