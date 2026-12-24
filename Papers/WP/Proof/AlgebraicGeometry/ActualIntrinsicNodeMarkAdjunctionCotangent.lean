import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIntrinsicIncidenceStandard
import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedMarkAdjunctionCotangent

/-! The actual intrinsic projective node mark has the old marked adjunction fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev A := NodeTensor.CoordinateRing B (u * v)
private abbrev E := actualUniversalNodeNativeAdjunction B (u * v)

local instance intrinsicMarkAdjunctionCommRing : CommRing (A u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

/-- The whole comparison of the actual expanded node with its original
intrinsic ideal-dual Proj. -/
def expandedIntrinsicNodeIso : expandedCurve u v ≅
    intrinsicSymmetricProj (A u v) (Module.Dual (A u v) (MarkedNodeIdeal u v)) :=
  expandedIncidenceProjIso u v ≪≫ (markedNodeIntrinsicIncidenceIso u v).symm

/-- This comparison carries the actual scheme-valued expanded marking
to the canonical intrinsic marking. -/
theorem expandedIntrinsicNodeIso_mark :
    expandedMark u v ≫ (expandedIntrinsicNodeIso u v).hom = markedNodeIntrinsicProjCanonicalMark u v := by
  rw [expandedIntrinsicNodeIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    ← markedNodeIntrinsicProjCanonicalMark_eq_expandedMark, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The intrinsic canonical node section carries the actual old native
adjunction fibre under the marked expansion comparison. -/
def intrinsicNodeMark_oldAdjunctionFibreIso :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
    letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
    conormal (markedNodeIntrinsicProjCanonicalMark u v) ≅
      tilde (ModuleCat.of B (B ⊗[A u v] E u v)) := by
  letI := expandedMark_originalAdjunctionCoefficientAlgebra u v
  letI := actualUniversalNodeNativeAdjunctionModule B (u * v)
  let e := expandedIntrinsicNodeIso u v
  let s := expandedMark u v
  let t := markedNodeIntrinsicProjCanonicalMark u v
  let g := expandedProjection u v
  let : IsProper (contraction u v) := contraction_isProper_of_incidenceProj u v
  let : IsSeparated g := inferInstanceAs (IsSeparated (contraction u v ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (OriginalRing u v)))))
  have hS : s ≫ g = 𝟙 _ := expandedMark_section u v
  let : IsClosedImmersion (s ≫ g) := hS.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  let : IsClosedImmersion s := IsClosedImmersion.of_comp s g
  have he : s ≫ e.hom = t := expandedIntrinsicNodeIso_mark u v
  let : IsClosedImmersion t := he ▸ inferInstanceAs (IsClosedImmersion (s ≫ e.hom))
  have hMark : s ≫ e.hom = 𝟙 _ ≫ t := he.trans (Category.id_comp _).symm
  have hCart : IsPullback s (𝟙 _) e.hom t := IsPullback.of_vert_isIso ⟨hMark⟩
  let α := conormalMap t s e.hom (𝟙 _) hMark
  have hα : IsIso α := BaseChange.openConormalMap_isIso t s e.hom (𝟙 _) hMark hCart
  exact ((Scheme.Modules.pullbackId _).app (conormal t)).symm ≪≫
    @asIso _ _ _ _ α hα ≪≫ expandedMark_oldAdjunctionFibreIso u v

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
