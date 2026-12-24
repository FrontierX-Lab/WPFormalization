import Papers.WP.Proof.Geometry.Node.NodeBranchCartesian
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentCharts
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The local affine intersection maps isomorphically to the actual global
P¹ component pullback. The proof uses an open immersion and its full range,
not an identification of scheme intersections from sets alone. -/
noncomputable section
namespace WP.Geometry.NodeIntersection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents

variable (K : Type*) [CommRing K] [IsDomain K]

scoped instance lineChartOpen : IsOpenImmersion (lineChartEmbedding K) :=
  lineChartEmbedding_isOpenImmersion K
scoped instance nodeChartOpen : IsOpenImmersion (ProjectiveNode.nodeChartEmbedding K) :=
  ProjectiveNode.nodeChartEmbedding_isOpenImmersion K
open scoped WP.Geometry.NodeIntersection

abbrev GlobalIntersection := pullback (componentMorphism K false) (componentMorphism K true)

theorem comparison_left_square : affineLeft K ≫ ProjectiveNode.nodeChartEmbedding K =
    lineChartEmbedding K ≫ componentMorphism K false :=
  (componentMorphism_affineBranch K false).symm

theorem comparison_right_square : affineRight K ≫ ProjectiveNode.nodeChartEmbedding K =
    lineChartEmbedding K ≫ componentMorphism K true :=
  (componentMorphism_affineBranch K true).symm

def comparison : AffineIntersection K ⟶ GlobalIntersection K :=
  pullback.map (affineLeft K) (affineRight K) (componentMorphism K false) (componentMorphism K true)
    (lineChartEmbedding K) (lineChartEmbedding K) (ProjectiveNode.nodeChartEmbedding K)
      (comparison_left_square K) (comparison_right_square K)

theorem comparison_isOpenImmersion : IsOpenImmersion (comparison K) := by
  dsimp only [comparison]
  infer_instance

theorem lineChartEmbedding_range : Set.range (lineChartEmbedding K) =
    (lineZChart K : Set (projectiveLine K)) := by
  change (((lineZChartIso K).inv ≫ (lineZChart K).ι).opensRange : Set (projectiveLine K)) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

omit [IsDomain K] in
theorem component_preimage_z (b : Bool) :
    componentMorphism K b ⁻¹ᵁ ProjectiveNode.zChart K = lineZChart K := by
  change Proj.map (projectionGraded K b) (component_relevant K b) ⁻¹ᵁ
    Proj.basicOpen (ProjectiveNode.grading K) (ProjectiveNode.variableClass K 2) =
      Proj.basicOpen (lineGrading K) (MvPolynomial.X 1)
  rw [Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen (lineGrading K)) (componentProjection_z K b)

set_option backward.isDefEq.respectTransparency false in
theorem comparison_surjective : Function.Surjective (comparison K) := by
  rw [← Set.range_eq_univ]
  dsimp only [comparison]
  rw [Scheme.Pullback.range_map]
  apply Set.eq_univ_of_forall
  intro p
  have hp : ((pullback.fst (componentMorphism K false) (componentMorphism K true)) ≫
      componentMorphism K false) p ∈
      Set.range (componentMorphism K false) ∩ Set.range (componentMorphism K true) :=
    (Scheme.Pullback.range_fst_comp _ _).le ⟨p, rfl⟩
  have hz := intersection_subset_zChart K hp
  constructor
  · rw [lineChartEmbedding_range]
    change (pullback.fst (componentMorphism K false) (componentMorphism K true)) p ∈
      (componentMorphism K false ⁻¹ᵁ ProjectiveNode.zChart K) at hz
    rwa [component_preimage_z] at hz
  · rw [lineChartEmbedding_range]
    have hz' : ((pullback.snd (componentMorphism K false) (componentMorphism K true)) ≫
        componentMorphism K true) p ∈ ProjectiveNode.zChart K := by
      rw [← pullback.condition]
      exact hz
    change (pullback.snd (componentMorphism K false) (componentMorphism K true)) p ∈
      (componentMorphism K true ⁻¹ᵁ ProjectiveNode.zChart K) at hz'
    rwa [component_preimage_z] at hz'

theorem comparison_isIso : IsIso (comparison K) := by
  let : IsOpenImmersion (comparison K) := comparison_isOpenImmersion K
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (comparison_surjective K)

scoped instance comparisonIsoInstance : IsIso (comparison K) := comparison_isIso K
open scoped WP.Geometry.NodeIntersection

def comparisonIso : AffineIntersection K ≅ GlobalIntersection K := asIso (comparison K)

theorem comparison_fst : comparison K ≫
    pullback.fst (componentMorphism K false) (componentMorphism K true) =
      pullback.fst (affineLeft K) (affineRight K) ≫ lineChartEmbedding K := by
  unfold comparison
  exact pullback.lift_fst _ _ _

theorem comparison_snd : comparison K ≫
    pullback.snd (componentMorphism K false) (componentMorphism K true) =
      pullback.snd (affineLeft K) (affineRight K) ≫ lineChartEmbedding K := by
  unfold comparison
  exact pullback.lift_snd _ _ _

end WP.Geometry.NodeIntersection
