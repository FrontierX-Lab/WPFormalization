import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Push
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.PointSupport

/-! OWN nonnegative support of the SAME point spectrum and actual pair.
Only the exact previously registered nonnegative closed-Laplacian leaf is
used in the actual application, not other PDE admissions in its module. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Spectral.FunnelSmallSpectrumProof

lemma densityEnergy_negative_zero (f : ℝ→ℝ) (hf : Continuous f) :
    (densityEnergyRadon f hf).toMeasure (Iio 0)=0 := by
  rw [densityEnergyRadon_measure,Measure.map_apply spectralEnergy_continuous.measurable measurableSet_Iio]
  have he:spectralEnergy ⁻¹' Iio 0=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hh:1/4+r^2<0:=hr
    nlinarith [sq_nonneg r]
  rw [he,measure_empty]

/-- Both genuine nonnegative pieces of the actual local signed measure are
supported on the nonnegative half-line. This precedes all NNReal transport. -/
theorem actual_pair_negative_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure (Iio 0)=0 ∧
      (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure (Iio 0)=0 := by
  change
    (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)+
      (densityEnergyRadon (fun r=>max (actualContinuousDensity Γ C E r) 0)
        ((actualContinuousDensity_continuous Γ C E hE hf).max continuous_const)).toMeasure) (Iio 0)=0 ∧
    ((densityEnergyRadon (fun r=>max (-actualContinuousDensity Γ C E r) 0)
      ((actualContinuousDensity_continuous Γ C E hE hf).neg.max continuous_const)).toMeasure+
      (Real.toNNReal (-actualThreshold Γ C E)) • Measure.dirac (1/4:ℝ)) (Iio 0)=0
  constructor
  · rw [Measure.add_apply,actual_point_negative_zero,densityEnergy_negative_zero,add_zero]
  · rw [Measure.add_apply,densityEnergy_negative_zero,zero_add]
    simp [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Iio]

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
