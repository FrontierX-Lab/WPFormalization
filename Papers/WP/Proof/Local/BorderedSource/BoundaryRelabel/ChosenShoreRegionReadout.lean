import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualShoreNativeCuspIncidence

/-! An open disk neighborhood of a selected deleted point determines
its true new native cusp vertex through the original shore readout. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush FiniteCut.GlobalFactory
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
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "q" c:max => cuspClassShift Γ c
local notation "a" c:max => cuspCutHeight (q c) (outerDepth Δ F z hz)
local notation "b" c:max => cuspCutHeight (q c) (finiteCutCoreDepth Δ F z hz)
local notation "Cylinder" c:max => actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
  (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)

/-- The actual selected marked cusp belongs to the true new component
containing its local punctured-disk neighborhood. -/
theorem actual_marked_shore_disk_region_reads_cusp_vertex
    (v : ConnectedComponents B) {W : Set (OrbitSurface Δ)}
    (J : actualRetainedPantsSet Δ F z v → W) (E : W → TwicePuncturedDisk)
    (hJ : ∀ p, (J p).val = closedPieceAmbientMap Δ F z p.val)
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hF : ∀ p, (E (J p)).val = f (P p.val).val)
    (hP : ∀ c, ∀ r : AddCircle (q c) × Ici (a c),
      (P (outerTailPoint Δ F z hz c r)).val.val.val = (Cylinder c) (r.1,heightCompress (a c) (b c) r.2.val))
    (c : ParabolicCuspClass Γ) (u : AddCircle (q c)) (F' : Finset (Classes.Primitive Δ))
    (d : Components Δ F') (U : Set ℂ) (hU : IsOpen U)
    (hMark : f (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inr c,u⟩) ∈ U)
    (hRegion : ∀ p : W, (E p).val ∈ U → p.val ∈ componentImage Δ F' d) :
    cuspVertex Δ F' (finiteCutCuspClassMap Δ F z hz c) = d := by
  let ray := actualRetainedShoreCuspRay Δ F z hz v c u
  have hT : Tendsto (fun t => (E (J (ray t))).val) atTop
      (𝓝 (f (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inr c,u⟩))) := by
    have h := (f.continuous.tendsto _).comp
      (actual_neck_push_cusp_ray_tendsto_marked_circle Δ F z hz hf hs hd P hP c u)
    exact h.congr' (Eventually.of_forall fun t => (hF (ray t)).symm)
  have hNear := hT.eventually_mem (hU.mem_nhds hMark)
  have hDeep := actual_retained_shore_cusp_ray_eventually_new_vertex Δ F z hz v c u F'
  obtain ⟨t,hT,hD⟩ := (hNear.and hDeep).exists
  have hD' := hRegion (J (ray t)) hT
  rw [hJ] at hD'
  by_contra hNe
  exact (disjoint_left.mp (componentImages_disjoint Δ F' hNe)) hD hD'

#print axioms actual_marked_shore_disk_region_reads_cusp_vertex

end WP.V5.BoundaryRelabelProposal
