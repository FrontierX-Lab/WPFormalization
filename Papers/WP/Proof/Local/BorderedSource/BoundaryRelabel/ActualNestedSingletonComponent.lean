import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalCutRefinement
import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Local.CutTree.WallGerms

/-! Inside a true coarse chamber, the original fine cut by one added
waist has precisely the singleton components of its own actual deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)

local notation "S" => componentSurface Γ A c
local notation "C" => componentRegion Γ A c

variable (a : PSLAxis (componentSurface Γ A c)) (b : PSLAxis Γ)

local notation "U" => (fun _ : Fin 1 => a)
local notation "B" => (fun _ : Fin 1 => b)

private theorem not_mem_original_singleton_cutOpen (G : SurfaceGroup) (p : PSLAxis G) (z : ℍ) :
    z ∉ cutOpen G (fun _ : Fin 1 => p) ↔ ∃ d : Deck G, z ∈ (fun z : ℍ => (d : PSL2) • z) '' range p.axis := by
  rw [cutOpen,mem_compl_iff,not_not,preimage_downstairsCut_eq_liftedWalls,mem_iUnion]
  constructor
  · rintro ⟨W,hW⟩
    obtain ⟨_,d,hd⟩ := W.property
    exact ⟨d,hd ▸ hW⟩
  · rintro ⟨d,hd⟩
    exact ⟨⟨_,0,d,rfl⟩,hd⟩

/-- Within the old physical chamber, any ambient deck translate of the
new inside waist which hits the chamber already comes from its own group. -/
theorem original_nested_singleton_cutOpen_iff
    (hAxis : range a.axis = range b.axis) (hInside : range b.axis ⊆ C)
    (z : ℍ) (hz : z ∈ C) :
    z ∈ cutOpen Γ B ↔ z ∈ cutOpen S U := by
  contrapose!
  rw [not_mem_original_singleton_cutOpen Γ b,not_mem_original_singleton_cutOpen S a]
  constructor
  · rintro ⟨d,y,hy,rfl⟩
    have hD := mem_componentStabilizer_of_point Γ A c d y (hInside hy) hz
    let e : Deck S := ⟨d,Subgroup.mem_map.mpr ⟨d,hD,rfl⟩⟩
    exact ⟨e,y,hAxis.symm ▸ hy,rfl⟩
  · rintro ⟨d,y,hy,rfl⟩
    let e : Deck Γ := ⟨d,subgroupPSL_le Γ (componentStabilizer Γ A c) d.property⟩
    exact ⟨e,y,hAxis ▸ hy,rfl⟩

/-- The exact nested refinement identifies a nonempty intersection of
the coarse chamber and its relative cut component, including its full
native deck group. -/
theorem original_nested_cut_component_of_open_iff {k q : ℕ}
    (A' : Fin k → PSLAxis Γ) (U' : Fin q → PSLAxis S)
    (hA : cutOpen Γ A' ⊆ cutOpen Γ A)
    (hCut : ∀ y ∈ C, y ∈ cutOpen Γ A' ↔ y ∈ cutOpen S U')
    (u : Vertex S U') (z : ℍ) (hzC : z ∈ C) (hzu : z ∈ componentRegion S U' u) :
    ∃ w : Vertex Γ A',
      componentRegion Γ A' w = C ∩ componentRegion S U' u ∧
      Deck (componentSurface Γ A' w) = Deck (componentSurface S U' u) := by
  let X := C ∩ componentRegion S U' u
  have hX : X ⊆ cutOpen Γ A' := by
    intro p hp
    exact (hCut p hp.1).mpr hp.2.1
  let w : Vertex Γ A' := ConnectedComponents.mk (⟨z,hX ⟨hzC,hzu⟩⟩ : CutPoint Γ A')
  have hzw : z ∈ componentRegion Γ A' w := ⟨_,rfl⟩
  have hConnected : IsPreconnected X := by
    apply klein_chart_openEmbedding.isEmbedding.isInducing.isPreconnected_image.mp
    rw [show klein '' X = (klein '' C) ∩ klein '' componentRegion S U' u from image_inter klein_injective]
    exact ((componentRegion_klein_convex Γ A c).inter (componentRegion_klein_convex S U' u)).isPreconnected
  have hCeq := componentRegion_eq_componentIn Γ A c ⟨z,hzC.1⟩ hzC.2
  have hUeq := componentRegion_eq_componentIn S U' u ⟨z,hzu.1⟩ hzu.2
  have hWeq := componentRegion_eq_componentIn Γ A' w ⟨z,hzw.1⟩ hzw.2
  have hWA : componentRegion Γ A' w ⊆ C := by
    rw [hCeq,hWeq]
    exact connectedComponentIn_mono z hA
  have hWU : componentRegion Γ A' w ⊆ cutOpen S U' := by
    intro p hp
    exact (hCut p (hWA hp)).mp hp.1
  have hReg : componentRegion Γ A' w = X := by
    apply subset_antisymm
    · refine subset_inter hWA ?_
      rw [hUeq]
      exact (hWeq.symm ▸ isPreconnected_connectedComponentIn).subset_connectedComponentIn hzw hWU
    · rw [hWeq]
      exact hConnected.subset_connectedComponentIn ⟨hzC,hzu⟩ hX
  refine ⟨w,hReg,?_⟩
  ext p
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hG : (g : PSL2) • z ∈ componentRegion Γ A' w := by
      have he := (mem_componentStabilizer_iff_region Γ A' w g).mp hg
      exact he ▸ mem_image_of_mem _ hzw
    have hC := mem_componentStabilizer_of_point Γ A c g z hzC (hWA hG)
    let d : Deck S := ⟨g,Subgroup.mem_map.mpr ⟨g,hC,rfl⟩⟩
    have hu : (d : PSL2) • z ∈ componentRegion S U' u := (hReg ▸ hG).2
    exact Subgroup.mem_map.mpr ⟨d,mem_componentStabilizer_of_point S U' u d z hzu hu,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp d.property
    change (g : PSL2) = (d : PSL2) at he
    have hGc : (g : PSL2) • z ∈ C :=
      (mem_componentStabilizer_iff_region Γ A c g).mp hg ▸ mem_image_of_mem _ hzC
    have hGu : (g : PSL2) • z ∈ componentRegion S U' u := by
      rw [he]
      exact (mem_componentStabilizer_iff_region S U' u d).mp hd ▸ mem_image_of_mem _ hzu
    have hG : (g : PSL2) • z ∈ componentRegion Γ A' w := hReg.symm ▸ ⟨hGc,hGu⟩
    exact Subgroup.mem_map.mpr ⟨g,mem_componentStabilizer_of_point Γ A' w g z hzw hG,he⟩

/-- Intersect the original singleton chamber with the actual retained
coarse chamber. Its true fine stabilizer is the literal singleton group. -/
theorem original_nested_singleton_component
    (hAxis : range a.axis = range b.axis) (hInside : range b.axis ⊆ C)
    (u : Vertex S U) (z : ℍ) (hzC : z ∈ C) (hzu : z ∈ componentRegion S U u) :
    ∃ w : Vertex Γ (Fin.snoc A b),
      componentRegion Γ (Fin.snoc A b) w = C ∩ componentRegion S U u ∧
      Deck (componentSurface Γ (Fin.snoc A b) w) = Deck (componentSurface S U u) := by
  let A' : Fin (m + 1) → PSLAxis Γ := Fin.snoc A b
  have hA : cutOpen Γ A' ⊆ cutOpen Γ A := by
    rw [show cutOpen Γ A' = cutOpen Γ A ∩ cutOpen Γ B from original_append_cut_open Γ A b]
    exact inter_subset_left
  have hU (y : ℍ) (hy : y ∈ C) : y ∈ cutOpen Γ A' ↔ y ∈ cutOpen S U := by
    rw [show cutOpen Γ A' = cutOpen Γ A ∩ cutOpen Γ B from original_append_cut_open Γ A b]
    exact (and_iff_right hy.1).trans (original_nested_singleton_cutOpen_iff Γ A c a b hAxis hInside y hy)
  exact original_nested_cut_component_of_open_iff Γ A c A' U hA hU u z hzC hzu

end WP.V5.BoundaryRelabelProposal
