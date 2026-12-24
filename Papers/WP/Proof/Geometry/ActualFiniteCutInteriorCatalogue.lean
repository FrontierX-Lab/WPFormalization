import Papers.WP.Proof.Geometry.ActualFiniteCutShortSpectrum
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageTransporter

/-! Interior primitive classes of an actual cut component are the
ambient classes wholly contained in the very same open component. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "U" => cutComponent Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Ω" => ambientComponentImage Δ F z

/-- The promoted class has the ambient projection of the original
intrinsic axis, including its actual trace. -/
theorem interiorCutPrimitiveImage_trace (c : InteriorCutPrimitive Δ F z) :
    Classes.trace Δ (interiorCutPrimitiveImage Δ F z hz c) =
      OrbitSurface.projection Δ '' range (Classes.representative Γ c.val).axis := by
  rw [interiorCutPrimitiveImage, Classes.trace_classOf]
  rfl

theorem interiorCutPrimitiveImage_trace_subset (c : InteriorCutPrimitive Δ F z) :
    Classes.trace Δ (interiorCutPrimitiveImage Δ F z hz c) ⊆ Ω := by
  rw [interiorCutPrimitiveImage_trace Δ F z hz]
  exact image_mono (interiorCutPrimitive_axis_subset Δ F z hz c)

omit [DiscreteTopology Δ] in
/-- A genuine ambient primitive whose trace lies in the physical open
component lifts to the actual component deck, with unchanged positive period.
The proof uses the same translated axis at all times. -/
theorem exists_interior_cut_axis_of_ambient_trace
    (c : Classes.Primitive Δ) (hc : Classes.trace Δ c ⊆ Ω) :
    ∃ (a : Δ) (v : PrimitiveAxis (DeckGroup Γ) univ),
      (∀ t, v.axis t = a • (Classes.representative Δ c).axis t) ∧
      v.period = Classes.length Δ c ∧ range v.axis ⊆ U ∧
      ((deckEquiv Γ).symm v.deck : SL(2,ℝ)) =
        ((a * (deckEquiv Δ).symm (Classes.representative Δ c).deck * a⁻¹ : Δ) : SL(2,ℝ)) := by
  let u := Classes.representative Δ c
  have hp (t : ℝ) : OrbitSurface.projection Δ (u.axis t) ∈ Ω := by
    apply hc
    rw [← Classes.class_representative Δ c, Classes.trace_classOf]
    exact ⟨u.axis t,mem_range_self t,rfl⟩
  obtain ⟨x,hx,he⟩ := hp 0
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Δ (u.axis 0) x).mp he.symm
  let v := cutLiftAxis Δ c a
  have hv0 : v 0 ∈ U := by
    change a • u.axis 0 ∈ U
    rwa [ha]
  have hOpen : range v ⊆ cutOpen Δ F := by
    rintro _ ⟨t,rfl⟩
    apply RegionCompletion.ambient_preimage_subset_cutOpen Δ F z
    change OrbitSurface.projection Δ (a • u.axis t) ∈ Ω
    rw [OrbitSurface.projection_smul]
    exact hp t
  have hU : range v ⊆ U := by
    have h : range v ⊆ cutComponent Δ F (v 0) :=
      (isPreconnected_range (cutLiftAxis_isometry Δ c a).continuous).subset_connectedComponentIn
        (mem_range_self 0) hOpen
    rwa [← cutComponent_eq_of_mem Δ F z (v 0) hv0] at h
  let q := cutLiftGenerator Δ c a
  have hq (t : ℝ) : q • v t = v (t + Classes.length Δ c) :=
    cutLiftGenerator_translates Δ c a t
  have hStab := mem_pieceStabilizer_of_point Δ F z q (v 0) hv0
    (by rw [hq]; exact hU (mem_range_self _))
  let q' : Γ := ⟨q,Subgroup.mem_map.mpr ⟨q,hStab,rfl⟩⟩
  let w : PrimitiveAxis (DeckGroup Γ) univ := {
    deck := deckEquiv Γ q'
    axis := v
    isometry := cutLiftAxis_isometry Δ c a
    period := Classes.length Δ c
    period_pos := u.period_pos
    translates := by
      intro t
      rw [deckEquiv_apply]
      exact cutLiftGenerator_translates Δ c a t
    in_domain := fun _ => mem_univ _
    primitive := by
      intro r m hm hr
      have h := congrArg (deckEquiv Γ).symm hr
      simp only [map_pow, MulEquiv.symm_apply_apply] at h
      let r' : Δ := ⟨(deckEquiv Γ).symm r, pieceGroup_le Δ F z ((deckEquiv Γ).symm r).property⟩
      apply cutLiftGenerator_primitive Δ c a r' m hm
      apply Subtype.ext
      exact congrArg (fun x : Γ => (x : SL(2,ℝ))) h }
  refine ⟨a,w,fun _ => rfl,rfl,hU,?_⟩
  simp only [w,MulEquiv.symm_apply_apply]
  rfl

end WP.Geometry.HyperbolicModel.FiniteCut
