import Papers.WP.Proof.Geometry.Node.ZeroMarkNodeCompatibility
import Papers.WP.Proof.Geometry.Node.ProjectiveNormalizationMarkedPoints

/-! The old genuine L-normalization and its original 0,1,infinity points map
to the same arbitrary K-field zero fibre with original marks/branches/residue.
No normalization base-change or new universal property is asserted. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralMarkedFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveNormalization WP.Geometry.ProjectiveNormalizationMarkedPoints
  WP.Geometry.GeneralFibreGlobal WP.Geometry.GeneralFieldFibre
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

def zeroNormalizationCover (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    (ProjectiveNormalization.genericMap L).normalization ⟶ GeneralFieldFibre.Fibre K L ρ :=
  (ProjectiveNormalization.genericMap L).fromNormalization ≫
    (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv

theorem zeroNormalizationCover_finite (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    IsFinite (zeroNormalizationCover K L ρ h0) := by
  let : IsFinite (ProjectiveNormalization.genericMap L).fromNormalization :=
    ProjectiveNormalization.fromNormalization_finite L
  dsimp only [zeroNormalizationCover]
  infer_instance

theorem zeroNormalizationCover_proper (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    IsProper (zeroNormalizationCover K L ρ h0) := by
  let : IsFinite (zeroNormalizationCover K L ρ h0) := zeroNormalizationCover_finite K L ρ h0
  infer_instance

@[reassoc] theorem zeroNormalizationCover_total (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNormalizationCover K L ρ h0 ≫ GeneralFieldFibre.toTotal K L ρ =
      (ProjectiveNormalization.genericMap L).fromNormalization ≫
        ProjectiveZeroFiber.specializationMorphism L ≫ GeneralFibreGlobal.totalMap K L ρ := by
  rw [zeroNormalizationCover, Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_total]

@[reassoc] theorem zeroNormalizationCover_ground (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNormalizationCover K L ρ h0 ≫ GeneralFieldFibre.structureMorphism K L ρ =
      (ProjectiveNormalization.genericMap L).fromNormalization ≫ ProjectiveNode.structureMorphism L := by
  rw [zeroNormalizationCover, Category.assoc, GeneralFibreGlobal.zeroFibreIso_inv_ground]

@[reassoc] theorem zeroNormalizationCover_K (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    zeroNormalizationCover K L ρ h0 ≫ GeneralFieldFibre.toTotal K L ρ ≫
      ProjectiveSmoothing.groundMorphism K =
        (ProjectiveNormalization.genericMap L).fromNormalization ≫ ProjectiveNode.structureMorphism L ≫
          Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, zeroNormalizationCover_ground_assoc]

@[reassoc] theorem normalizationBranch_cover (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫ zeroNormalizationCover K L ρ h0 =
      ProjectiveNodeComponents.componentMorphism L b ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv := by
  rw [ProjectiveNormalizationMarkedPoints.branchIntoNormalization, zeroNormalizationCover,
    Category.assoc, ProjectiveNormalization.normalizationIso_inv_from_assoc,
    ProjectiveNormalizationMarkedPoints.componentInjection_cover_assoc]

@[reassoc] theorem normalizationBranch_affine (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNodeComponents.lineChartEmbedding L ≫
      ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫ zeroNormalizationCover K L ρ h0 =
        GeneralFieldFibre.zNodeBranch K L ρ h0 b ≫ GeneralFieldFibre.zToFibre K L ρ := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom).mp
  simp only [Category.assoc, normalizationBranch_cover_assoc,
    Iso.inv_hom_id, Category.comp_id, zNodeBranch_zeroIso]

@[reassoc] theorem normalizationPoint_node (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 0 ≫ zeroNormalizationCover K L ρ h0 =
      GeneralFieldFibre.zNodeOrigin K L ρ h0 ≫ GeneralFieldFibre.zToFibre K L ρ := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom).mp
  rw [zeroNormalizationCover]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ProjectiveNormalizationMarkedPoints.normalizationPoint_node,
    zNodeOrigin_zeroIso]

@[reassoc] theorem normalizationPoint_one (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 1 ≫ zeroNormalizationCover K L ρ h0 =
      fieldMark K L ρ (ProjectiveZeroMarkedPoints.movingLabel b) := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom).mp
  rw [zeroNormalizationCover]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ProjectiveNormalizationMarkedPoints.normalizationPoint_one,
    fieldMark_zeroFibreIso]

@[reassoc] theorem normalizationPoint_infinity (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 2 ≫ zeroNormalizationCover K L ρ h0 =
      fieldMark K L ρ (ProjectiveZeroMarkedPoints.infinityLabel b) := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom).mp
  rw [zeroNormalizationCover]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ProjectiveNormalizationMarkedPoints.normalizationPoint_infinity,
    fieldMark_zeroFibreIso]

@[reassoc] theorem normalizationPoint_ground (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (b : Bool) (j : Fin 3) : ProjectiveNormalizationMarkedPoints.normalizationPoint L b j ≫
      zeroNormalizationCover K L ρ h0 ≫ GeneralFieldFibre.structureMorphism K L ρ = 𝟙 _ := by
  rw [zeroNormalizationCover_ground]
  exact ProjectiveNormalizationMarkedPoints.normalizationPoint_ground L b j

@[reassoc] theorem normalizationPoint_K (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (b : Bool) (j : Fin 3) : ProjectiveNormalizationMarkedPoints.normalizationPoint L b j ≫
      zeroNormalizationCover K L ρ h0 ≫ GeneralFieldFibre.toTotal K L ρ ≫
        ProjectiveSmoothing.groundMorphism K =
          Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, normalizationPoint_ground_assoc]

theorem normalization_branch_special_points (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 0 ≫ zeroNormalizationCover K L ρ h0 =
      GeneralFieldFibre.zNodeOrigin K L ρ h0 ≫ GeneralFieldFibre.zToFibre K L ρ ∧
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 1 ≫ zeroNormalizationCover K L ρ h0 =
      fieldMark K L ρ (ProjectiveZeroMarkedPoints.movingLabel b) ∧
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 2 ≫ zeroNormalizationCover K L ρ h0 =
      fieldMark K L ρ (ProjectiveZeroMarkedPoints.infinityLabel b) ∧
    Pairwise (fun i j : Fin 3 => Disjoint
      (Set.range (ProjectiveNormalizationMarkedPoints.normalizationPoint L b i))
      (Set.range (ProjectiveNormalizationMarkedPoints.normalizationPoint L b j))) :=
  ⟨normalizationPoint_node K L ρ h0 b, normalizationPoint_one K L ρ h0 b,
    normalizationPoint_infinity K L ρ h0 b,
    ProjectiveNormalizationMarkedPoints.normalizationPoints_pairwise_disjoint L b⟩

end WP.Geometry.GeneralMarkedFibre
