import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassChartBounds
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ConditionalMetric
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Charts

/-! The actual finite-valued intrinsic metric on the original filled
surface, without a finite-area or closed-sphere assumption. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

@[reducible] def groupPseudoEMetric : PseudoEMetricSpace (FilledPoint Γ) :=
  PseudoEMetricSpace.ofEDistOfTopology (intrinsicEDist (groupActualWeight Γ))
    (intrinsicEDist_self (groupActualWeight Γ)) (group_intrinsicEDist_symm Γ)
    (group_intrinsicEDist_triangle Γ) (group_intrinsicEDist_hasBasis Γ)

@[reducible] def groupEMetric : EMetricSpace (FilledPoint Γ) :=
  letI := groupPseudoEMetric Γ
  EMetricSpace.ofT0PseudoEMetricSpace (FilledPoint Γ)

/-- The literal global C¹ path infimum, on the actual filled carrier and
its original topology. Finiteness follows from connectedness. -/
@[reducible] def groupMetric : MetricSpace (FilledPoint Γ) :=
  letI := groupEMetric Γ
  EMetricSpace.toMetricSpace edist_ne_top_of_preconnected

theorem groupMetric_topology :
    (groupMetric Γ).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (FilledPoint Γ)) := rfl

theorem groupMetric_edist (p q : FilledPoint Γ) :
    letI := groupMetric Γ
    edist p q = intrinsicEDist (groupActualWeight Γ) p q := rfl

end WP.V5.Spectral.ActualFilledNormal
