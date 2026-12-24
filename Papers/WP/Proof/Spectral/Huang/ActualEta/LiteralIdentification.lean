import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour
import Papers.WP.Proof.Spectral.Huang.ActualEta.Identification
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Realization

/-! Same-source identification of the actual exceptional measure. Its
whole physical multiplier pushforward is retained, including the point
at which endpoint atoms could have occurred. -/
noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.ActualEta
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanSource NormalQuadraticWaist NativeFullAssembly
open ModelDistribution ZetaSplit MeasureTheory Set

/-- The physical waist intensity has its literal Poincaré-exponent
coordinate on its entire positive support. -/
theorem physical_model_multiplier_eq_literal_map (b : HuangBump) :
    physicalModelMultiplierMeasure b = physicalWaistWeightMeasure.map (literalModelCoordinate b) := by
  rw [physical_model_multiplier_eq_map]
  apply Measure.map_congr
  have hpos : ∀ᵐ s ∂physicalWaistWeightMeasure, s ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with s hs
  exact (literal_model_coordinate_eq b s hs).symm

/-- The same-source conclusion from the contour and jump argument.
The positively characterized WP exceptional measure is constructed
before the comparison with the entire actual physical model measure. -/
theorem literal_closed_funnel_exceptional_measure
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b,
      V.measureOnReal = physicalWaistWeightMeasure.map (literalModelCoordinate b) ∧
      V.measureOnReal {huangMultiplierA b} = 0 := by
  obtain ⟨V⟩ := ActualMeanCorrection.exists_actual_source_exceptional_realization G H A B W D b
  have heq : V.measureOnReal = physicalModelMultiplierMeasure b :=
    source_actual_exceptional_model_identification_with_continuation G H A b V B W D
      SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
      (literalSchulzeZeta SchulzePrior.joint_normalized_continuity)
      (literal_schulze_zeta_continuation SchulzePrior.joint_normalized_continuity)
  exact ⟨V, heq.trans (physical_model_multiplier_eq_literal_map b),
    heq ▸ physical_model_no_upper_atom b⟩

end WP.V5.Spectral.ActualEta
