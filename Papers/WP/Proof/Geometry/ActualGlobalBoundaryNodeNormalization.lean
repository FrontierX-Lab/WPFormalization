import Papers.WP.Proof.Geometry.ActualGlobalBoundaryFibreIdentifications

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
namespace WP.Geometry.GlobalBoundary
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open ComponentStability Prestable GlobalFourMarked
variable (K L : Type) [Field K] [Field L] (σ : K →+* L) (i : Fin 3)

def component (b : Bool) : projectiveLine L ⟶ Fibre K L σ i :=
  componentMorphism L b ≫ (conicIso K L σ i).inv

instance component_closed (b : Bool) : IsClosedImmersion (component K L σ i b) := by
  have := componentMorphism_isClosedImmersion L b
  dsimp only [component]
  infer_instance

@[reassoc] theorem component_ground (b : Bool) : component K L σ i b ≫
    pullback.snd (projection K) (boundaryPoint K L σ i) =
      NonzeroProjectiveLine.lineStructureMorphism L := by
  rw [component, Category.assoc, conicIso_inv_ground]
  exact ZeroMarkedRigidity.component_ground L b

@[reassoc] theorem component_conicIso (b : Bool) :
    component K L σ i b ≫ (conicIso K L σ i).hom = componentMorphism L b := by
  rw [component, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem component_range (b : Bool) : Set.range (component K L σ i b) =
    (conicIso K L σ i).hom ⁻¹' Set.range (componentMorphism L b) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (congrArg (fun f : projectiveLine L ⟶ ProjectiveNode.conic L => f t)
      (component_conicIso K L σ i b)).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply (conicIso K L σ i).hom.injective
    exact (congrArg (fun f : projectiveLine L ⟶ ProjectiveNode.conic L => f t)
      (component_conicIso K L σ i b)).trans ht

theorem fibre_components (Z : Set (Fibre K L σ i)) :
    Z ∈ irreducibleComponents (Fibre K L σ i) ↔
      Z = Set.range (component K L σ i false) ∨ Z = Set.range (component K L σ i true) := by
  constructor
  · intro hZ
    have h := (conic_components L _).mp (component_image (conicIso K L σ i) hZ)
    rcases h with h | h
    · left
      have h' := congrArg (fun W => (conicIso K L σ i).hom ⁻¹' W) h
      rw [Set.preimage_image_eq _ (conicIso K L σ i).hom.injective, ← component_range] at h'
      exact h'
    · right
      have h' := congrArg (fun W => (conicIso K L σ i).hom ⁻¹' W) h
      rw [Set.preimage_image_eq _ (conicIso K L σ i).hom.injective, ← component_range] at h'
      exact h'
  · rintro (rfl | rfl)
    · rw [component_range]
      exact component_preimage (conicIso K L σ i) (branch_is_component L false)
    · rw [component_range]
      exact component_preimage (conicIso K L σ i) (branch_is_component L true)

theorem components_cover : Set.range (component K L σ i false) ∪
    Set.range (component K L σ i true) = Set.univ := by
  rw [component_range, component_range, ← Set.preimage_union, componentMorphism_cover]
  exact Set.preimage_univ

def node : Spec (CommRingCat.of L) ⟶ Fibre K L σ i :=
  nodeSection L ≫ (conicIso K L σ i).inv

@[reassoc] theorem origin_component (b : Bool) : NodeIntersection.projectiveOrigin L ≫
    component K L σ i b = node K L σ i := by
  rw [component, ← Category.assoc, NodeIntersection.projectiveOrigin_to_node]
  rfl

theorem intersection_isPullback : IsPullback
    (NodeIntersection.projectiveOrigin L) (NodeIntersection.projectiveOrigin L)
    (component K L σ i false) (component K L σ i true) := by
  apply (NodeIntersection.global_isPullback L).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (conicIso K L σ i).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp]
    rfl
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp]
    rfl

def nodeChart : Prestable.NodeModel L ⟶ Fibre K L σ i :=
  ProjectiveNode.nodeChartEmbedding L ≫ (conicIso K L σ i).inv

instance nodeChart_open : IsOpenImmersion (nodeChart K L σ i) := by
  dsimp only [nodeChart]
  infer_instance

@[reassoc] theorem nodeChart_ground : nodeChart K L σ i ≫
    pullback.snd (projection K) (boundaryPoint K L σ i) = Prestable.nodeGround L := by
  rw [nodeChart, Category.assoc, conicIso_inv_ground, ProjectiveNode.nodeChartEmbedding_base]
  rfl

@[reassoc] theorem nodeChart_conicIso : nodeChart K L σ i ≫ (conicIso K L σ i).hom =
    ProjectiveNode.nodeChartEmbedding L := by
  rw [nodeChart, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem node_residue :
    Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue L).toRingHom) ≫ nodeChart K L σ i =
      node K L σ i := by
  rw [nodeChart, ← Category.assoc]
  rfl

def nodePoint : Fibre K L σ i := nodeChart K L σ i (Prestable.nodeOrigin L)

def nodeNeighbourhood : NodeNeighbourhood
    (pullback.snd (projection K) (boundaryPoint K L σ i)) (nodePoint K L σ i) where
  U := NodeModel L
  toCurve := nodeChart K L σ i
  toNode := 𝟙 _
  point := Prestable.nodeOrigin L
  curve_point := rfl
  origin_point := rfl
  ground_square := by rw [nodeChart_ground, Category.id_comp]

@[reassoc] theorem nodeChart_toField : nodeChart K L σ i ≫ (toFieldIso K L σ i).hom =
    Prestable.fieldNodeEmbedding K L (zeroSpecialization K L σ)
      (zeroSpecialization_scalar K L σ) := by
  apply (cancel_mono (GeneralFibreGlobal.zeroFibreIso K L (zeroSpecialization K L σ)
    (zeroSpecialization_scalar K L σ)).hom).mp
  change nodeChart K L σ i ≫ (conicIso K L σ i).hom = _
  rw [nodeChart_conicIso]
  exact (GeneralMarkedFibre.zeroNodeEmbedding_zeroIso K L _ _).symm

theorem nodePoint_toField : (toFieldIso K L σ i).hom (nodePoint K L σ i) =
    Prestable.fieldNodePoint K L (zeroSpecialization K L σ) (zeroSpecialization_scalar K L σ) := by
  change (toFieldIso K L σ i).hom (nodeChart K L σ i (Prestable.nodeOrigin L)) = _
  rw [← Scheme.Hom.comp_apply, nodeChart_toField]
  rfl

theorem smooth_away_node (x : Fibre K L σ i) (hx : x ≠ nodePoint K L σ i) :
    SmoothAt (pullback.snd (projection K) (boundaryPoint K L σ i)) x := by
  rcases Prestable.field_zero_smooth_or_origin K L (zeroSpecialization K L σ)
    (zeroSpecialization_scalar K L σ) ((toFieldIso K L σ i).hom x) with hs | hn
  · have hg : (toFieldIso K L σ i).inv ≫
        pullback.snd (projection K) (boundaryPoint K L σ i) =
          GeneralFieldFibre.structureMorphism K L (zeroSpecialization K L σ) := by
      rw [Iso.inv_comp_eq]
      exact (toFieldIso_ground K L σ i).symm
    have h := smoothAt_transport (toFieldIso K L σ i).symm _ hg hs
    simpa only [Iso.symm_hom, Scheme.hom_inv_apply] using h
  · exact (hx ((toFieldIso K L σ i).hom.injective
      (hn.trans (nodePoint_toField K L σ i).symm))).elim

def normalizationCover : (ProjectiveNormalization.genericMap L).normalization ⟶ Fibre K L σ i :=
  (ProjectiveNormalization.genericMap L).fromNormalization ≫ (conicIso K L σ i).inv

instance normalizationCover_finite : IsFinite (normalizationCover K L σ i) := by
  have := ProjectiveNormalization.fromNormalization_finite L
  dsimp only [normalizationCover]
  infer_instance

@[reassoc] theorem normalizationBranch_cover (b : Bool) :
    ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫ normalizationCover K L σ i =
      component K L σ i b := by
  rw [normalizationCover, ← Category.assoc, ComponentStability.normalizationBranch_from]
  rfl

@[reassoc] theorem conicMark_inverse (j : Fin 4) : conicMark L j ≫ (conicIso K L σ i).inv =
    mark K L σ i ((SmoothParameterChanges.labelPermutation i).symm j) := by
  have h := mark_conicIso K L σ i ((SmoothParameterChanges.labelPermutation i).symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem normalizationPoint_node (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 0 ≫ normalizationCover K L σ i =
      node K L σ i := by
  rw [normalizationCover, ← Category.assoc,
    ProjectiveNormalizationMarkedPoints.normalizationPoint_node]
  rfl

@[reassoc] theorem normalizationPoint_one (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 1 ≫ normalizationCover K L σ i =
      mark K L σ i ((SmoothParameterChanges.labelPermutation i).symm (movingLabel b)) := by
  rw [normalizationCover, ← Category.assoc,
    ProjectiveNormalizationMarkedPoints.normalizationPoint_one, conicMark_inverse]

@[reassoc] theorem normalizationPoint_infinity (b : Bool) :
    ProjectiveNormalizationMarkedPoints.normalizationPoint L b 2 ≫ normalizationCover K L σ i =
      mark K L σ i ((SmoothParameterChanges.labelPermutation i).symm (infinityLabel b)) := by
  rw [normalizationCover, ← Category.assoc,
    ProjectiveNormalizationMarkedPoints.normalizationPoint_infinity, conicMark_inverse]

end WP.Geometry.GlobalBoundary
