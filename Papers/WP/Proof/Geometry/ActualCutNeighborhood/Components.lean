import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Distance
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity

/-! Different genuine lift components have disjoint actual core interiors.
Boundary contact is retained; nothing here discards repeated formal sides or
infers that distinct boundary slots have distinct ambient geodesic shadows. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem mem_pieceGroup_iff_stabilizes_component
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (δ : Δ) :
    (δ:SL(2,ℝ))∈FiniteCut.pieceGroup Δ F z ↔
      (fun x : ℍ => δ • x) '' FiniteCut.cutComponent Δ F z=FiniteCut.cutComponent Δ F z := by
  constructor
  · intro h
    obtain ⟨η,hη,he⟩ := Subgroup.mem_map.mp h
    have heq : η=δ := Subtype.ext he
    exact heq ▸ hη
  · intro h
    exact Subgroup.mem_map.mpr ⟨δ,h,rfl⟩

theorem external_deck_core_interiors_disjoint
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (δ : Δ) (hδ : (δ:SL(2,ℝ))∉FiniteCut.pieceGroup Δ F z) :
    Disjoint ((fun x : ℍ => δ • x) '' interior (FiniteCut.pieceDomain Δ F z))
      (interior (FiniteCut.pieceDomain Δ F z)) := by
  rw [FiniteCut.pieceDomain_interior_eq_component Δ F z hz]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ hda
  have hs := FiniteCut.mem_pieceStabilizer_of_point Δ F z δ a ha hda
  exact hδ (Subgroup.mem_map.mpr ⟨δ,hs,rfl⟩)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem ambient_component_image_deck
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F) (δ : Δ) :
    FiniteCut.ambientComponentImage Δ F (δ • z)=FiniteCut.ambientComponentImage Δ F z := by
  unfold FiniteCut.ambientComponentImage
  rw [←FiniteCut.image_cutComponent Δ F δ z hz, Set.image_image]
  simp only [OrbitSurface.projection_smul]

theorem distinct_physical_components_core_interiors_disjoint
    (F : Finset (Classes.Primitive Δ)) (z w : ℍ)
    (hz : z∈FiniteCut.cutOpen Δ F) (hw : w∈FiniteCut.cutOpen Δ F)
    (hne : FiniteCut.ambientComponentImage Δ F z≠FiniteCut.ambientComponentImage Δ F w)
    (δ : Δ) :
    Disjoint ((fun x : ℍ => δ • x) '' interior (FiniteCut.pieceDomain Δ F z))
      (interior (FiniteCut.pieceDomain Δ F w)) := by
  rw [FiniteCut.pieceDomain_interior_eq_component Δ F z hz,
    FiniteCut.pieceDomain_interior_eq_component Δ F w hw]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ hda
  have hmem : δ • a∈FiniteCut.cutComponent Δ F (δ • z) := by
    rw [←FiniteCut.image_cutComponent Δ F δ z hz]
    exact ⟨a,ha,rfl⟩
  have he : FiniteCut.cutComponent Δ F (δ • z)=FiniteCut.cutComponent Δ F w :=
    (FiniteCut.cutComponent_eq_of_mem Δ F (δ • z) (δ • a) hmem).trans
      (FiniteCut.cutComponent_eq_of_mem Δ F w (δ • a) hda).symm
  have he' : FiniteCut.ambientComponentImage Δ F (δ • z)=
      FiniteCut.ambientComponentImage Δ F w := congrArg (fun C => OrbitSurface.projection Δ '' C) he
  exact hne ((ambient_component_image_deck Δ F z hz δ).symm.trans he')

end WP.V5.Stage1.CutNeighborhood
