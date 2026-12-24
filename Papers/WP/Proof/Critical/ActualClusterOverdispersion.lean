import Papers.WP.Proof.Critical.ClusterOverdispersion
import Papers.WP.Proof.Critical.ActualPantsFigureEight

/-! The original cluster overdispersion formula and strict inequality
with the Rivin witness constructed on the same physical cluster family. -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 0

open scoped NNReal ENNReal

universe u v w

namespace WP.Critical.PantsCluster

open WP.External WP.External.PantsCluster WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortBorderedLoopGeometry
open WP.External.ShortComplementaryRegionGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.ShortBorderedSingleCurveGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.Probability MeasureTheory ProbabilityTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Equation (14.24) in the corrected v5 PDF (14.22 in the original TeX)
and strict overdispersion above the original `2 * arcosh 3` threshold.
The independent Poisson laws and the ordinary cluster geometry are retained. -/
theorem critical_cluster_overdispersion_of_native_pants
    (D : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource D M)
    (F : Family.{u,w}) (U : UniquenessClassics F) (deform : DeformationClassics F)
    (BC : ∀ s, PrimitiveBoundaryClassics (F.model s) (F.boundary s))
    (LS : ∀ s, BorderedLoopStraighteningClassics (F.model s) (F.boundary s))
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : ∀ s, BorderedPeripheralClassics (F.model s) (F.boundary s))
    (SC : ∀ s, BorderedSingleCurveBoundaryClassics (F.model s) (F.boundary s))
    (c : ℝ) (hc : 0 < c) (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hN : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN)
    (hP : IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP) :
    ClusterOverdispersionConclusion F c
      (canonicalClusterSuperpositionLaw F deform BC LS J PC PP SC QN QP) :=
  critical_cluster_overdispersion F deform BC LS J PC PP SC
    (figureEightClassics_of_native_pants F U D M N (by unfold WP.Stable; decide))
    c hc QN QP hN hP

end WP.Critical.PantsCluster
