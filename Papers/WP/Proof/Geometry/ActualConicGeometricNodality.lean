import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.Geometry.Node.GeneralFibreSmoothChartOpens
import Papers.WP.Proof.AlgebraicGeometry.ProperCurveCohomologicalGenusZero

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.GeneralFieldFibre
namespace WP.Geometry.Prestable

variable {L : Type} [Field L] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of L)) (r : Y ⟶ Spec (CommRingCat.of L))
    (j : X ⟶ Y) [IsOpenImmersion j] (hj : j ≫ r = q)

include hj in
theorem smoothAt_open_image {x : X} (h : SmoothAt q x) : SmoothAt r (j x) := by
  obtain ⟨U, i, hi, u, hu, hs⟩ := h
  refine ⟨U, i ≫ j, ?_, u, ?_, ?_⟩
  · have := hi; infer_instance
  · simpa only [Scheme.Hom.comp_apply] using congrArg j hu
  · rw [Category.assoc, hj]; exact hs

def NodeNeighbourhood.openImage {x : X} (c : NodeNeighbourhood q x) :
    NodeNeighbourhood r (j x) where
  U := c.U
  toCurve := c.toCurve ≫ j
  toNode := c.toNode
  curveEtale := by have := c.curveEtale; infer_instance
  nodeEtale := c.nodeEtale
  point := c.point
  curve_point := by simpa only [Scheme.Hom.comp_apply] using congrArg j c.curve_point
  origin_point := c.origin_point
  ground_square := by rw [Category.assoc, hj]; exact c.ground_square

variable (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L)

/-- The actual original field fibre Z chart, parameterised by the genuine affine node. -/
def fieldNodeEmbedding (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    NodeModel L ⟶ GeneralFieldFibre.Fibre K L ρ :=
  (GeneralFieldFibre.zChartNodeIso K L ρ h0).inv ≫ GeneralFieldFibre.zToFibre K L ρ

instance fieldNodeEmbedding_open (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    IsOpenImmersion (fieldNodeEmbedding K L ρ h0) := by
  dsimp only [fieldNodeEmbedding]
  infer_instance

theorem fieldNodeEmbedding_ground (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    fieldNodeEmbedding K L ρ h0 ≫ GeneralFieldFibre.structureMorphism K L ρ =
      nodeGround L := by
  exact GeneralFieldFibre.zChartNodeIso_inv_ground K L ρ h0

theorem fieldNodeEmbedding_range (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    (fieldNodeEmbedding K L ρ h0).opensRange = GeneralFieldFibre.chartOpen K L ρ 2 := by
  change (((GeneralFieldFibre.zChartNodeIso K L ρ h0).inv ≫
    GeneralFieldFibre.zToFibre K L ρ).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, GeneralFibreSmooth.zToFibre_range]

def fieldNodePoint (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    GeneralFieldFibre.Fibre K L ρ := fieldNodeEmbedding K L ρ h0 (nodeOrigin L)

def fieldNodeNeighbourhood (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    NodeNeighbourhood (GeneralFieldFibre.structureMorphism K L ρ)
      (fieldNodePoint K L ρ h0) where
  U := NodeModel L
  toCurve := fieldNodeEmbedding K L ρ h0
  toNode := 𝟙 _
  point := nodeOrigin L
  curve_point := rfl
  origin_point := rfl
  ground_square := by rw [fieldNodeEmbedding_ground, Category.id_comp]

/-- Every point of the ORIGINAL zero field fibre is smooth except possibly its one actual origin.
This retains the complete three-chart cover and does not assert nonsmoothness by a label. -/
theorem field_zero_smooth_or_origin (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (x : GeneralFieldFibre.Fibre K L ρ) :
    SmoothAt (GeneralFieldFibre.structureMorphism K L ρ) x ∨
      x = fieldNodePoint K L ρ h0 := by
  have hx : x ∈ ⨆ i : Fin 3, GeneralFieldFibre.chartOpen K L ρ i := by
    rw [GeneralFieldFibre.chartOpens_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  fin_cases i
  · change x ∈ GeneralFieldFibre.infinityOpen K L ρ false at hi
    rw [← GeneralFieldFibre.polynomialChart_range K L ρ false] at hi
    obtain ⟨y, rfl⟩ := hi
    exact Or.inl ⟨Spec (CommRingCat.of (Polynomial L)),
      GeneralFieldFibre.polynomialChart K L ρ false, inferInstance, y, rfl,
      GeneralFibreSmooth.polynomialChart_relativeDimension_one K L ρ false⟩
  · change x ∈ GeneralFieldFibre.infinityOpen K L ρ true at hi
    rw [← GeneralFieldFibre.polynomialChart_range K L ρ true] at hi
    obtain ⟨y, rfl⟩ := hi
    exact Or.inl ⟨Spec (CommRingCat.of (Polynomial L)),
      GeneralFieldFibre.polynomialChart K L ρ true, inferInstance, y, rfl,
      GeneralFibreSmooth.polynomialChart_relativeDimension_one K L ρ true⟩
  · change x ∈ GeneralFieldFibre.chartOpen K L ρ 2 at hi
    rw [← fieldNodeEmbedding_range K L ρ h0] at hi
    obtain ⟨y, rfl⟩ := hi
    by_cases hy : y = nodeOrigin L
    · exact Or.inr (congrArg (fieldNodeEmbedding K L ρ h0) hy)
    · exact Or.inl (smoothAt_open_image (nodeGround L)
        (GeneralFieldFibre.structureMorphism K L ρ) (fieldNodeEmbedding K L ρ h0)
        (fieldNodeEmbedding_ground K L ρ h0) (node_smooth_away_origin L y hy))

theorem field_zero_atWorstNodal (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    AtWorstNodal (GeneralFieldFibre.structureMorphism K L ρ) := by
  intro x
  rcases field_zero_smooth_or_origin K L ρ h0 x with hs | hx
  · exact Or.inl hs
  · exact Or.inr ⟨hx.symm ▸ fieldNodeNeighbourhood K L ρ h0⟩

/-- Arbitrary characteristic, arbitrary non-surjective rho, and BOTH zero/nonzero cases. -/
theorem field_atWorstNodal : AtWorstNodal (GeneralFieldFibre.structureMorphism K L ρ) := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact field_zero_atWorstNodal K L ρ h0
  · have := GeneralFibreGlobal.nonzero_relativeDimension_one K L ρ h0
    exact atWorstNodal_of_smooth _

end WP.Geometry.Prestable
