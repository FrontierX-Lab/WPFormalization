import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedPantsEndCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetainedCuspHeightLimit

/-! A radial ray of the original chamber tends to its named compact-core
neck under the actual neck push used by the retained pants atlas. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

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
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "q" c:max => cuspClassShift Γ c
local notation "a" c:max => cuspCutHeight (q c) (outerDepth Δ F z hz)
local notation "b" c:max => cuspCutHeight (q c) (finiteCutCoreDepth Δ F z hz)
local notation "Cylinder" c:max => actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
  (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)

/-- Actual compact-core coordinates approach the originally marked point
of the deep neck circle, retaining its angular parameter. -/
theorem actual_neck_push_cusp_ray_tendsto_marked_circle
    (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hP : ∀ c, ∀ r : AddCircle (q c) × Ici (a c),
      (P (outerTailPoint Δ F z hz c r)).val.val.val = (Cylinder c) (r.1,heightCompress (a c) (b c) r.2.val))
    (c : ParabolicCuspClass Γ) (u : AddCircle (q c)) :
    Tendsto (fun t : ℝ => (P (outerTailPoint Δ F z hz c (u,⟨max t (a c),show (a c) ≤ max t (a c) from le_max_right _ _⟩))).val)
      atTop (𝓝 (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inr c,u⟩)) := by
  have hMax : Tendsto (fun t : ℝ => max t (a c)) atTop atTop :=
    tendsto_atTop_mono (fun t => le_max_left t (a c)) tendsto_id
  have hHeight := (heightCompress_tendsto_top (a c) (b c)).comp hMax
  have hCyl := ((Cylinder c).continuous.tendsto (u,b c)).comp (tendsto_const_nhds.prodMk_nhds hHeight)
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  have hLimit : (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inr c,u⟩).val.val = (Cylinder c) (u,b c) := rfl
  rw [hLimit]
  exact hCyl.congr' (Eventually.of_forall fun t => (hP c (u,⟨max t (a c),show (a c) ≤ max t (a c) from le_max_right _ _⟩)).symm)

#print axioms actual_neck_push_cusp_ray_tendsto_marked_circle

end WP.V5.BoundaryRelabelProposal
