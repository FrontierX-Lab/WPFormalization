import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualShoreMarkedPointLimits
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourCuspOldShoreLabels

/-! The genuine fixed-angle encircling ray reaches the same labelled
ambient cusp in any original fine cut at sufficiently deep height. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => ConvexDomain.boundary Γ C
local notation "q" c:max => cuspClassShift Γ c
local notation "a" c:max => cuspCutHeight (q c) (outerDepth Δ F z hz)

/-- Projecting a fixed-angle ray to the original ambient quotient
eventually lies in its specified original cusp at every positive depth. -/
theorem actual_retained_shore_cusp_ray_eventually_ambient
    (v : ConnectedComponents B) (c : ParabolicCuspClass Γ) (u : AddCircle (q c))
    (δ : ℝ) (hδ : 0 < δ) (hquarter : δ ≤ 1/4) :
    ∀ᶠ t : ℝ in atTop,
      closedPieceAmbientMap Δ F z (actualRetainedShoreCuspRay Δ F z hz v c u t).val ∈
        cuspClassRegionAt Δ δ (finiteCutCuspClassMap Δ F z hz c) := by
  filter_upwards [eventually_ge_atTop (max (cuspCutHeight (q c) (1/4))
    (cuspCutHeight (q c) δ) + 1)] with t ht
  rw [←finiteCutCuspRegion_ambient Δ F z hz δ c]
  let p := (actualRetainedShoreCuspRay Δ F z hz v c u t).val
  refine ⟨p.val,?_,rfl⟩
  rw [cuspClassRegionAt_representative]
  have hY₀ : cuspCutHeight (q c) (1/4) < max t (a c) := by
    have := le_max_left (cuspCutHeight (q c) (1/4)) (cuspCutHeight (q c) δ)
    linarith [le_max_left t (a c)]
  have hY₁ : cuspCutHeight (q c) δ < max t (a c) := by
    have := le_max_right (cuspCutHeight (q c) (1/4)) (cuspCutHeight (q c) δ)
    linarith [le_max_left t (a c)]
  change ((actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) (outerDepth Δ F z hz)
    ((outerDepth_bounds Δ F z hz).1.trans (outerDepth_bounds Δ F z hz).2.1)
    (outerDepth_bounds Δ F z hz).2.2.2
    (u,⟨max t (a c),show a c ≤ max t (a c) from le_max_right _ _⟩)).val) ∈ _
  rw [actualClosedTailHomeomorph_coe]
  exact (actualCylinderInclusion_mem_cuspRegion_iff Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) δ hδ hquarter (u,max t (a c)) hY₀).mpr hY₁

/-- Every sufficiently deep point of the actual same ray selects the
original labelled cusp vertex for an arbitrary new native fine cut. -/
theorem actual_retained_shore_cusp_ray_eventually_new_vertex
    (v : ConnectedComponents B) (c : ParabolicCuspClass Γ) (u : AddCircle (q c))
    (F' : Finset (Classes.Primitive Δ)) :
    ∀ᶠ t : ℝ in atTop,
      closedPieceAmbientMap Δ F z (actualRetainedShoreCuspRay Δ F z hz v c u t).val ∈
        componentImage Δ F' (cuspVertex Δ F' (finiteCutCuspClassMap Δ F z hz c)) := by
  filter_upwards [actual_retained_shore_cusp_ray_eventually_ambient Δ F z hz v c u
    (ambientCuspDepth Δ F') (ambientCuspDepth_pos Δ F') (ambientCuspDepth_lt_quarter Δ F').le] with t ht
  exact ambient_cusp_in_vertex Δ F' _ ht

#print axioms actual_retained_shore_cusp_ray_eventually_new_vertex

end WP.V5.BoundaryRelabelProposal
