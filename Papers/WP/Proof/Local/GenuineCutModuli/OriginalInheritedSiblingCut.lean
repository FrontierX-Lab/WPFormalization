import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeInheritedFineChamberCut
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent

/-! A fine cuff assigned to another original child cannot meet this
child's true lifted coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.LeafNeighborhood

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r n : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "E" => componentEquiv Δ κ hi hs hd hf β
local notation "z" c:max => GlobalFactory.lift Δ F ((E).symm c)

/-- The two original coarse images are disjoint whenever their true marked
factory vertices differ. -/
theorem original_distinct_coarse_chamber_images_disjoint (c d : Fin (D).components) (hne : c ≠ d) :
    Disjoint (ambientComponentImage Δ F (z c)) (ambientComponentImage Δ F (z d)) := by
  have hImg (v : Components Δ F) : ambientComponentImage Δ F (GlobalFactory.lift Δ F v) = componentImage Δ F v := by
    rw [factory_image_eq Δ F (GlobalFactory.lift Δ F v) (lift_mem Δ F v)]
    congr 1
    unfold factoryVertex
    have hPoint : (⟨OrbitSurface.projection Δ (GlobalFactory.lift Δ F v),lift_mem Δ F v⟩ : complement Δ F) =
        GlobalFactory.representative Δ F v := Subtype.ext (lift_project Δ F v)
    rw [hPoint,representative_spec]
  rw [hImg,hImg]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxOpen : x ∈ complement Δ F := by
    rw [←componentImages_cover Δ F]
    exact mem_iUnion.mpr ⟨(E).symm c,hx⟩
  have hc := (componentImage_iff Δ F ((E).symm c) ⟨x,hxOpen⟩).mp hx
  have hd := (componentImage_iff Δ F ((E).symm d) ⟨x,hxOpen⟩).mp hy
  exact hne ((E).symm.injective (hc.symm.trans hd))

/-- All ambient lifts of a true fine cuff in a sibling coarse chamber
avoid the original relative open chamber. -/
theorem original_sibling_fine_cut_avoids_coarse_chamber (c d : Fin (D).components) (hne : c ≠ d)
    (a : Classes.Primitive Δ) (hTrace : Classes.trace Δ a ⊆ ambientComponentImage Δ F (z d)) :
    cutComponent Δ F (z c) ⊆ cutOpen Δ {a} := by
  classical
  intro x hx
  change OrbitSurface.projection Δ x ∉ cutTrace Δ {a}
  intro hxWall
  have hp : OrbitSurface.projection Δ x ∈ ambientComponentImage Δ F (z c) := mem_image_of_mem _ hx
  have hWall : OrbitSurface.projection Δ x ∈ Classes.trace Δ a := by
    obtain ⟨b,hb,hMem⟩ := hxWall
    exact (Finset.mem_singleton.mp hb) ▸ hMem
  exact Set.disjoint_left.mp
    (original_distinct_coarse_chamber_images_disjoint Δ κ hi hs hd hf β c d hne) hp (hTrace hWall)

/-- A retained physical wall receives in the fine diagram the same signed
boundary label as at its original coarse chamber. This applies to loops as
well because the order is read upstairs at the fixed wall lift. -/
theorem original_retained_wall_coarse_sign_reads_fine_vertex
    (F₁ F₀ : Finset (Classes.Primitive Δ))
    (hSimple : ∀ a ∈ F₁, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hDisjoint : ∀ a ∈ F₁, ∀ b ∈ F₁, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (z₁ z₀ : ℍ) (hz₁ : z₁ ∈ cutOpen Δ F₁) (hz₀ : z₀ ∈ cutOpen Δ F₀)
    (hInside : z₁ ∈ cutComponent Δ F₀ z₀) (a : Classes.Primitive Δ)
    (ha₁ : a ∈ F₁) (ha₀ : a ∈ F₀) (d : Δ)
    (hWall : axisLift Δ a d ⊆ frontier (pieceDomain Δ F₁ z₁)) :
    ((globalSideEquiv Δ F₁ hSimple hDisjoint).symm (⟨a,ha₁⟩,cutLiftSide Δ z₀ a d)).1 =
      factoryVertex Δ F₁ z₁ hz₁ := by
  rw [← original_cutLiftSide_eq_of_component Δ F₀ z₀ hz₀ a ha₀ d z₁ hInside]
  exact original_signed_vertex_of_frontier_lift Δ F₁ hSimple hDisjoint z₁ hz₁ a ha₁ d hWall

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
