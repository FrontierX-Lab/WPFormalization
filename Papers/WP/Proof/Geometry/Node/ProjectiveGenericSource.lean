import Papers.WP.Proof.Geometry.Node.ProjectiveBranchNodeChart
import Papers.WP.Proof.Geometry.Node.NodeNormalizationUniversal

/-! The fixed generic source is the actual product of the two polynomial
fraction fields. Its maps preserve the old branch/node and K structure. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory Polynomial NodeAlgebra NodeBranchFinite NodeNormalization
open ProjectiveBranchCover
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover

variable (K : Type*) [Field K]

abbrev GenericScheme := Spec (CommRingCat.of (FractionRing K[X] × FractionRing K[X]))

def genericToBranches : GenericScheme K ⟶ Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (fractionInclusion K))

def genericNode : GenericScheme K ⟶ Spec (CommRingCat.of (CoordinateRing K)) :=
  genericToBranches K ≫ branchMorphism K

def genericToSource : GenericScheme K ⟶ Source K :=
  genericToBranches K ≫ branchChartEmbedding K

def genericMap : GenericScheme K ⟶ ProjectiveNode.conic K :=
  genericToSource K ≫ coverMorphism K

theorem genericMap_node : genericMap K = genericNode K ≫ ProjectiveNode.nodeChartEmbedding K := by
  rw [genericMap, genericToSource, Category.assoc, branchChart_square, ← Category.assoc]
  rfl

def fractionSourceIso : GenericScheme K ≅ Spec (CommRingCat.of (FractionRing (CoordinateRing K))) :=
  Scheme.Spec.mapIso (totalQuotientEquiv K).toRingEquiv.toCommRingCatIso.op

theorem genericToBranches_sourceIso : genericToBranches K =
    (fractionSourceIso K).hom ≫ totalToBranchesMorphism K := by
  change Spec.map (CommRingCat.ofHom (fractionInclusion K)) =
    Spec.map (CommRingCat.ofHom (totalQuotientEquiv K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (branchTotalQuotientEmbedding K))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (totalQuotientEquiv_branchEmbedding K a).symm

theorem genericNode_sourceIso : genericNode K =
    (fractionSourceIso K).hom ≫ totalQuotientMorphism K := by
  rw [genericNode, genericToBranches_sourceIso, Category.assoc, totalToBranches_structure]

scoped instance conicQuasiSeparatedSpace : QuasiSeparatedSpace (ProjectiveNode.conic K) := by
  let : IsProper (ProjectiveNode.structureMorphism K) := ProjectiveNode.structureMorphism_proper K
  exact quasiSeparatedSpace_of_quasiSeparated (ProjectiveNode.structureMorphism K)

open scoped WP.Geometry.ProjectiveNormalization

scoped instance genericMap_quasiCompact : QuasiCompact (genericMap K) := by infer_instance
scoped instance genericMap_quasiSeparated : QuasiSeparated (genericMap K) := by infer_instance
scoped instance genericNode_quasiCompact : QuasiCompact (genericNode K) := by
  dsimp only [genericNode, genericToBranches, branchMorphism]
  infer_instance
scoped instance genericNode_quasiSeparated : QuasiSeparated (genericNode K) := by infer_instance

theorem genericMap_ground : genericMap K ≫ ProjectiveNode.structureMorphism K =
    Spec.map (CommRingCat.ofHom (algebraMap K (BranchFractions K))) := by
  rw [genericMap_node, Category.assoc, ProjectiveNode.nodeChartEmbedding_base, genericNode,
    genericToBranches, branchMorphism, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change fractionInclusion K (branchInclusion K (algebraMap K (CoordinateRing K) c)) = _
  rw [AlgHom.commutes]
  apply Prod.ext <;> rfl

end WP.Geometry.ProjectiveNormalization
