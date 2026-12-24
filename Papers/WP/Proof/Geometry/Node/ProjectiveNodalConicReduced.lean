import Papers.WP.Proof.Geometry.Node.NodeCoordinateReduced
import Papers.WP.Proof.Geometry.Node.GeneralFibreClassification

/-! The original projective XY=0 conic is reduced on its genuine XYZ charts. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveNodalReduced
open Polynomial HomogeneousLocalization AlgebraicGeometry
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveZeroInfinity
variable (K : Type*) [CommRing K] [IsDomain K]

theorem standardChartRing_reduced (i : Fin 3) :
    _root_.IsReduced (Away (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)) := by
  fin_cases i
  · exact isReduced_of_injective (ProjectiveZeroInfinity.chartPolynomialEquiv K false).toRingHom
      (ProjectiveZeroInfinity.chartPolynomialEquiv K false).injective
  · exact isReduced_of_injective (ProjectiveZeroInfinity.chartPolynomialEquiv K true).toRingHom
      (ProjectiveZeroInfinity.chartPolynomialEquiv K true).injective
  · let : _root_.IsReduced (NodeAlgebra.CoordinateRing K) := NodeReduced.coordinateRing_reduced K
    exact isReduced_of_injective (ProjectiveNode.chartNodeEquiv K).toRingHom
      (ProjectiveNode.chartNodeEquiv K).injective

def standardAffineCover : (ProjectiveNode.conic K).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (ProjectiveNode.grading K)
    (ProjectiveNode.variableClass K) (fun i => ProjectiveNode.variableClass_degree_one K i)
      (fun _ => Nat.zero_lt_one) (ProjectiveZeroFiber.special_irrelevant_le_variables K)

theorem conic_reduced : IsReduced (ProjectiveNode.conic K) := by
  let U := standardAffineCover K
  have (i : U.openCover.I₀) : IsReduced (U.openCover.X i) := by
    change Fin 3 at i
    change IsReduced (Spec (CommRingCat.of
      (Away (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i))))
    let : _root_.IsReduced (Away (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)) :=
      standardChartRing_reduced K i
    infer_instance
  exact IsReduced.of_openCover (ProjectiveNode.conic K) U.openCover

theorem complexConic_reduced : IsReduced ProjectiveNode.complexConic := conic_reduced ℂ
end WP.Geometry.ProjectiveNodalReduced
