import Papers.WP.Proof.Geometry.Node.SectionCoefficientCompatibility

/-! The same global zero-fibre iso identifies original marks, the actual
constructor node chart, both original branches and the original residue. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralMarkedFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.GeneralFibreGlobal WP.Geometry.GeneralFieldFibre
  WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
section ScalarZero
variable (L : Type*) [Field L]

@[reassoc] theorem scalarMark_zeroOrigin (i : Fin 4) : scalarMark L 0 i ≫
    (ScalarFibreGeometry.scalarZeroOriginIso L).hom = ProjectiveZeroMarkedPoints.zeroMark L i := by
  apply pullback.hom_ext
  · rw [Category.assoc, ScalarFibreGeometry.scalarZeroOriginIso_hom_fst,
      scalarMark_total, ProjectiveZeroMarkedPoints.zeroMark_fst, ScalarFibreGeometry.scalarZeroPoint_eq]
  · rw [Category.assoc, ScalarFibreGeometry.scalarZeroOriginIso_hom_snd,
      scalarMark_ground, ProjectiveZeroMarkedPoints.zeroMark_snd]

@[reassoc] theorem scalarMark_conicIso (c : L) (h0 : c = 0) (i : Fin 4) :
    scalarMark L c i ≫ (GeneralFibreGlobal.scalarConicIso L c h0).hom =
      ProjectiveZeroMarkedPoints.conicMark L i := by
  subst c
  change scalarMark L 0 i ≫ (ScalarFibreGeometry.conicScalarZeroIso L).inv = _
  rw [ScalarFibreGeometry.conicScalarZeroIso, Iso.trans_inv, Iso.symm_inv,
    ← Category.assoc, scalarMark_zeroOrigin]
  rfl
end ScalarZero

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

@[reassoc] theorem fieldMark_zeroFibreIso (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (i : Fin 4) : fieldMark K L ρ i ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom =
      ProjectiveZeroMarkedPoints.conicMark L i := by
  rw [GeneralFibreGlobal.zeroFibreIso, Iso.trans_hom, ← Category.assoc,
    fieldMark_fibreIso, scalarMark_conicIso]

def zeroNodeEmbedding (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    Spec (CommRingCat.of (NodeAlgebra.CoordinateRing L)) ⟶ GeneralFieldFibre.Fibre K L ρ :=
  (GeneralFieldFibre.zChartNodeIso K L ρ h0).inv ≫ GeneralFieldFibre.zToFibre K L ρ

@[reassoc] theorem zeroNodeEmbedding_total (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNodeEmbedding K L ρ h0 ≫ GeneralFieldFibre.toTotal K L ρ =
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.nodeCoefficientMap K L ρ)) ≫
        ProjectiveZeroFiber.familyZEmbedding K := by
  rw [zeroNodeEmbedding, Category.assoc, GeneralFieldFibre.zChart_square,
    ← Category.assoc, GeneralFieldFibre.zChartNodeIso_inv_plane]
@[reassoc] theorem zeroNodeEmbedding_ground (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNodeEmbedding K L ρ h0 ≫ GeneralFieldFibre.structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (NodeAlgebra.CoordinateRing L))) :=
  GeneralFieldFibre.zChartNodeIso_inv_ground K L ρ h0

@[reassoc] theorem nodeCoefficient_spec :
    Spec.map (CommRingCat.ofHom (GeneralFieldFibre.nodeCoefficientMap K L ρ)) =
      ProjectiveZeroFiber.nodeQuotientMorphism L ≫
        Spec.map (CommRingCat.ofHom (GeneralFieldFibre.coefficientPlaneMap K L ρ)) := by
  rw [ProjectiveZeroFiber.nodeQuotientMorphism, ← Spec.map_comp]
  rfl

@[reassoc] theorem zeroNodeEmbedding_zeroIso (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNodeEmbedding K L ρ h0 ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom =
      ProjectiveNode.nodeChartEmbedding L := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [zeroNodeEmbedding_total, Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_total,
      ← Category.assoc, ProjectiveZeroFiber.specialization_on_nodeChart,
      Category.assoc, GeneralFibreGlobal.totalMap_z, ← Category.assoc, ← nodeCoefficient_spec]
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [zeroNodeEmbedding_ground, Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_ground,
      ProjectiveNode.nodeChartEmbedding_base]

@[reassoc] theorem zNodeBranch_intoFibre (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    GeneralFieldFibre.zNodeBranch K L ρ h0 b ≫ GeneralFieldFibre.zToFibre K L ρ =
      Spec.map (CommRingCat.ofHom (ProjectiveNodeComponents.selectedBranch L b).toRingHom) ≫
        zeroNodeEmbedding K L ρ h0 := by
  exact Category.assoc _ _ _

@[reassoc] theorem zNodeBranch_zeroIso (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    GeneralFieldFibre.zNodeBranch K L ρ h0 b ≫ GeneralFieldFibre.zToFibre K L ρ ≫
      (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom =
        ProjectiveNodeComponents.lineChartEmbedding L ≫ ProjectiveNodeComponents.componentMorphism L b := by
  rw [← Category.assoc, zNodeBranch_intoFibre, Category.assoc, zeroNodeEmbedding_zeroIso,
    ProjectiveNodeComponents.componentMorphism_affineBranch]

@[reassoc] theorem zNodeOrigin_intoFibre (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    GeneralFieldFibre.zNodeOrigin K L ρ h0 ≫ GeneralFieldFibre.zToFibre K L ρ =
      Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue L).toRingHom) ≫
        zeroNodeEmbedding K L ρ h0 := by
  exact Category.assoc _ _ _

@[reassoc] theorem zNodeOrigin_zeroIso (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    GeneralFieldFibre.zNodeOrigin K L ρ h0 ≫ GeneralFieldFibre.zToFibre K L ρ ≫
      (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom = ProjectiveNodeComponents.nodeSection L := by
  rw [← Category.assoc, zNodeOrigin_intoFibre, Category.assoc, zeroNodeEmbedding_zeroIso]
  rfl

@[reassoc] theorem zNodeOrigin_K (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    GeneralFieldFibre.zNodeOrigin K L ρ h0 ≫ GeneralFieldFibre.zToFibre K L ρ ≫
      GeneralFieldFibre.toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
        Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, GeneralFieldFibre.zNodeOrigin_ground_assoc]

end WP.Geometry.GeneralMarkedFibre
