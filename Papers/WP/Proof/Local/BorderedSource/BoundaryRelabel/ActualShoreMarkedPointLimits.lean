import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChosenSeamEndLimits

/-! Transfer actual open piece points to the marked deleted disk points
by the genuine radial cusp rays and by approach to a real physical circle. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => ConvexDomain.boundary Γ C
local notation "U" => {p : Space Γ C | p.val ∈ componentOrbitImage Δ F z}
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "q" c:max => cuspClassShift Γ c
local notation "a" c:max => cuspCutHeight (q c) (outerDepth Δ F z hz)
local notation "b" c:max => cuspCutHeight (q c) (finiteCutCoreDepth Δ F z hz)
local notation "Cylinder" c:max => actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
  (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)

/-- Each original point of the actual closed piece is approached within
its literal open chamber, in the actual piece quotient topology. -/
theorem closed_piece_point_mem_closure_of_original_open_points (p : Space Γ C) :
    p ∈ closure U := by
  apply closure_subtype.mpr
  have hIn : componentOrbitImage Δ F z ⊆ imageDomain Γ C := image_mono subset_closure
  have hIm : Subtype.val '' U = componentOrbitImage Δ F z := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      exact hw
    · intro w hw
      exact ⟨⟨w,hIn hw⟩,hw,rfl⟩
  rw [hIm]
  obtain ⟨w,hw,he⟩ := p.property
  rw [←he]
  exact mem_closure_image (OrbitSurface.continuous_projection Γ).continuousAt hw

private theorem original_open_piece_point_not_boundary (p : Space Γ C) (hp : p ∈ U) :
    p ∉ B := by
  have hSub : componentOrbitImage Δ F z ⊆ interior (imageDomain Γ C) :=
    interior_maximal (image_mono subset_closure)
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (cutComponent_open Δ F z))
  exact fun h => disjoint_left.mp disjoint_interior_frontier (hSub hp) h

/-- The actual chosen original radial ray belongs to the genuine
retained open shore before taking its compact-core limit. -/
def actualRetainedShoreCuspRay (v : ConnectedComponents B)
    (c : ParabolicCuspClass Γ) (u : AddCircle (q c)) (t : ℝ) :
    actualRetainedPantsSet Δ F z v :=
  let w := outerTailPoint Δ F z hz c (u,⟨max t (a c),show a c ≤ max t (a c) from le_max_right _ _⟩)
  ⟨w,fun h => False.elim (original_open_piece_point_not_boundary Δ F z w
    (outer_support Δ F z hz c (outerTailPoint_mem Δ F z hz c _)) h)⟩

/-- In the exact chosen shore chart, each actual cusp ray approaches its
deleted point as determined by the original compact-core circle. -/
theorem actual_retained_shore_cusp_ray_disk_limit
    (v : ConnectedComponents B) (E : actualRetainedPantsSet Δ F z v ≃ₜ TwicePuncturedDisk)
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hF : ∀ p : actualRetainedPantsSet Δ F z v, (E p).val = f (P p.val).val)
    (hP : ∀ c, ∀ r : AddCircle (q c) × Ici (a c),
      (P (outerTailPoint Δ F z hz c r)).val.val.val = (Cylinder c) (r.1,heightCompress (a c) (b c) r.2.val))
    (c : ParabolicCuspClass Γ) (u : AddCircle (q c)) :
    Tendsto (fun t => (E (actualRetainedShoreCuspRay Δ F z hz v c u t)).val) atTop
      (𝓝 (f (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inr c,u⟩))) := by
  have h := (f.continuous.tendsto _).comp
    (actual_neck_push_cusp_ray_tendsto_marked_circle Δ F z hz hf hs hd P hP c u)
  exact h.congr' (Eventually.of_forall fun t => (hF (actualRetainedShoreCuspRay Δ F z hz v c u t)).symm)

/-- In the actual compact-core chart, the original physical boundary
point is a limit of its own true open shore before it is deleted. -/
theorem actual_retained_shore_physical_disk_limit
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (p : Space Γ C) :
    f (P p).val ∈ closure ((fun w : Space Γ C => f (P w).val) '' U) :=
  mem_closure_image (f.continuous.comp (continuous_subtype_val.comp P.continuous)).continuousAt
    (closed_piece_point_mem_closure_of_original_open_points Δ F z p)

#print axioms actual_retained_shore_cusp_ray_disk_limit
#print axioms actual_retained_shore_physical_disk_limit

end WP.V5.BoundaryRelabelProposal
