import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Physical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.AmbientPositive
open WP WP.External CriticalCountProof CriticalMeanProof
open WP.V5.Task2.CriticalMoving PhysicalEnergy PhysicalFamily PositiveDensityLimit
open Set MeasureTheory Filter
open scoped _root_.Topology CompactlySupported

/-- The original Omega characterization ALONE determines the physical
Radon family. No ambient geometry, source S/RH, law, convergence or no-atom
premise is used. The actual proper energy embedding retains energy zero. -/
theorem ambient_characterization_unique
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
 (b:HuangBump)(L testBound:ℝ)(hL:1≤L)(hTestBound:0≤testBound)
 (hTest:∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
 (nu mu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:AmbientCharacterization M nu)(hmu:AmbientCharacterization M mu):nu=mu:=by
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
 funext lam
 apply radon_measure_ext
 apply emb.measurableEmbedding.map_injective
 let : IsLocallyFiniteMeasure ((nu lam).toMeasure.map (energyToAboveOne b)):=hfinite (nu lam)
 let : IsLocallyFiniteMeasure ((mu lam).toMeasure.map (energyToAboveOne b)):=hfinite (mu lam)
 apply WP.V5.Spectral.PositiveDensityRadon.locally_finite_measure_eq_of_multiplier_tests
 intro psi
 rw [emb.measurableEmbedding.integral_map,emb.measurableEmbedding.integral_map]
 exact tendsto_nhds_unique (hnu b L testBound hL hTestBound hTest lam psi)
   (hmu b L testBound hL hTestBound hTest lam psi)

/-- The auxiliary common length and amplitude are supplied by the actual
bump construction. Only the normal admissible multiplier remains. -/
theorem ambient_characterization_determines_family
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)(b:HuangBump)
 (nu mu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:AmbientCharacterization M nu)(hmu:AmbientCharacterization M mu):nu=mu:=by
 obtain ⟨L,testBound,hL,hTestBound,_ha,hTest⟩:=WP.V5.Spectral.CriticalCountProof.actual_bump_tests b
 exact ambient_characterization_unique M b L testBound hL hTestBound hTest nu mu hnu hmu

end WP.V5.Spectral.AmbientPositive
