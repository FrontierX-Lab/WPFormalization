import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalShoreFaceGerm
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualShoreMarkedPointLimits

/-! An actual physical half-side, approached from its original true
shore, selects the new labelled fine vertex dictated by its mark. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => ConvexDomain.boundary Γ C
local notation "Ke" => finiteCutCompactCore Δ F z hz

/-- The marked actual retained physical half-side belongs to the true
new component containing its punctured-disk neighborhood. -/
theorem actual_marked_shore_disk_region_reads_physical_vertex
    (v : ConnectedComponents B) {W : Set (OrbitSurface Δ)}
    (J : actualRetainedPantsSet Δ F z v → W) (E : W → TwicePuncturedDisk)
    (hJ : ∀ p, (J p).val = closedPieceAmbientMap Δ F z p.val)
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hF : ∀ p, (E (J p)).val = f (P p.val).val)
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (hc' : c ∈ F') (b : Bool) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hSide : cutLiftSide Δ z c γ = b)
    (x : ℍ) (hx : x ∈ axisLift Δ c γ) (p : Space Γ C) (hp : p.val = OrbitSurface.projection Γ x)
    (d : Components Δ F') (U : Set ℂ) (hU : IsOpen U)
    (hMark : f (P p).val ∈ U)
    (hRegion : ∀ p : W, (E p).val ∈ U → p.val ∈ componentImage Δ F' d) :
    ((globalSideEquiv Δ F' hS' hD').symm (⟨c,hc'⟩,b)).1 = d := by
  let d' := ((globalSideEquiv Δ F' hS' hD').symm (⟨c,hc'⟩,b)).1
  let w := lift Δ F' d'
  obtain ⟨δ,hδ,hDside⟩ := original_global_signed_side_realized_at_lift Δ F' hS' hD' c hc' b
  have hw := lift_mem Δ F' d'
  have hDeep := original_same_signed_side_eventually_in_new_chamber Δ F F' hS' hD' z w hz hw
    c hc hc' γ δ hδ (hSide.trans hDside.symm) x hx
  let g : Space Γ C → ℂ := fun q => f (P q).val
  have hg : Continuous g := f.continuous.comp (continuous_subtype_val.comp P.continuous)
  obtain ⟨V,hV,hEq⟩ := (isOpen_induced_iff (f := (Subtype.val : Space Γ C → OrbitSurface Γ))).mp
    (hU.preimage hg)
  have hPV : OrbitSurface.projection Γ x ∈ V := by
    have h := hMark
    change p ∈ g ⁻¹' U at h
    rw [←hEq] at h
    exact hp ▸ h
  let _ : NeBot (𝓝[cutComponent Δ F z] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((pieceDomain_closed Δ F z).frontier_subset (hL hx))
  have hNear : ∀ᶠ u in 𝓝[cutComponent Δ F z] x, OrbitSurface.projection Γ u ∈ V :=
    (((OrbitSurface.continuous_projection Γ).tendsto x).eventually_mem (hV.mem_nhds hPV)).filter_mono inf_le_left
  have hOld : ∀ᶠ u in 𝓝[cutComponent Δ F z] x, u ∈ cutComponent Δ F z := self_mem_nhdsWithin
  obtain ⟨u,hu,hUV,hNew⟩ := (hOld.and (hNear.and hDeep)).exists
  let q : Space Γ C := ⟨OrbitSurface.projection Γ u,⟨u,subset_closure hu,rfl⟩⟩
  have hIn : componentOrbitImage Δ F z ⊆ interior (imageDomain Γ C) :=
    interior_maximal (image_mono subset_closure)
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (cutComponent_open Δ F z))
  let q' : actualRetainedPantsSet Δ F z v := ⟨q,fun h => False.elim
    (disjoint_left.mp disjoint_interior_frontier (hIn ⟨u,hu,rfl⟩) h)⟩
  have hQU : g q ∈ U := by
    change q ∈ g ⁻¹' U
    rw [←hEq]
    exact hUV
  have hPoint := hRegion (J q') (by rw [hF]; exact hQU)
  rw [hJ] at hPoint
  change ambientMap Δ F z (OrbitSurface.projection Γ u) ∈ _ at hPoint
  rw [ambientMap_project] at hPoint
  by_contra hNe
  exact (disjoint_left.mp (componentImages_disjoint Δ F' hNe)) hNew hPoint

#print axioms actual_marked_shore_disk_region_reads_physical_vertex

end WP.V5.BoundaryRelabelProposal
