import Papers.WP.Proof.Geometry.JointCarrierArea.ActualPieceArea
import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.NativeTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.V5.Stage1.PrimitiveFilling WP.V5.Stage1.StrongTrace

/-- Nullity inside a partial intrinsic source uses its actual interior,
not an unproved complete-domain assertion for a bordered piece. -/
theorem interior_primitive_area_zero (B : BorderedGeometry.{u,v})
    (gamma : B.curves.Primitive) (hI : B.curves.trace gamma ⊆ intrinsicInterior B) :
    B.surface.area (B.curves.trace gamma) = 0 := by
  let a := B.curves.representative gamma
  apply source_project_null_interior B.surface (range a.axis)
    a.isometry.isClosedEmbedding.isClosed_range.measurableSet
    (primitive_axis_volume_zero_without_lift B.surface a)
  rintro z ⟨t,rfl⟩
  exact (WP.V5.Local.BoundaryWords.source_project_mem_interior_iff B.surface _ (a.in_domain t)).mp
    (hI ⟨a.axis t,mem_range_self t,rfl⟩)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

/-- WHOLE finite-family native graph dictionary. This is not the existing
singleton identification with a selected one-curve trace. Every original
curve is lifted to this very intrinsic core with its full physical trace. -/
theorem nativeGraph_eq_finite_trace_union :
    ∃ beta : s → (Q).model.curves.Primitive,
      (∀ gamma, (Q).primitiveProjection (beta gamma) = gamma.val ∧
        (Q).model.curves.trace (beta gamma) ⊆ intrinsicInterior (Q).model) ∧
      nativeGraph B hc l s z hz N hN hNon = ⋃ gamma : s, (Q).model.curves.trace (beta gamma) := by
  have hex (gamma : s) := SupportFilling.exists_native_primitive_interior Q
    (CoreAmbientCut.actualCorePiece_region B hc l s z hz N hN hNon) gamma.val
    (CoreAmbientCut.actualCorePiece_contains B hc l s z hz N hN hNon gamma.val gamma.property)
  choose beta hbeta hI using hex
  refine ⟨beta,fun gamma => ⟨hbeta gamma,hI gamma⟩,?_⟩
  rw [nativeGraph_point_dictionary B hc l s z hz N hN hNon]
  ext p
  constructor
  · rintro ⟨hpN,hpI⟩
    rw [hN] at hpN
    obtain ⟨gamma,hgamma,hpγ⟩ := mem_iUnion₂.mp hpN
    let q : s := ⟨gamma,hgamma⟩
    have he : (Q).point p ∈ (Q).point '' (Q).model.curves.trace (beta q) := by
      rw [←WP.Critical.PantsCluster.intrinsicPiece_trace_projection,hbeta q]
      exact hpγ
    obtain ⟨v,hv,he⟩ := he
    have hvp : v = p := (Q).interior_injective (hI q hv) hpI he
    exact mem_iUnion.mpr ⟨q,hvp ▸ hv⟩
  · intro hp
    obtain ⟨gamma,hp⟩ := mem_iUnion.mp hp
    refine ⟨?_,hI gamma hp⟩
    rw [hN]
    apply mem_iUnion₂.mpr
    refine ⟨gamma.val,gamma.property,?_⟩
    rw [←hbeta gamma,WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
    exact ⟨p,hp,rfl⟩

/-- The SAME native graph deleted by the finite boundary-cycle components
has zero INTRINSIC area, with no full-domain or singleton shortcut. -/
theorem nativeGraph_area_zero :
    (Q).model.surface.area (nativeGraph B hc l s z hz N hN hNon) = 0 := by
  obtain ⟨beta,hbeta,he⟩ := nativeGraph_eq_finite_trace_union B hc l s z hz N hN hNon
  rw [he]
  exact measure_iUnion_null fun gamma => interior_primitive_area_zero (Q).model (beta gamma) (hbeta gamma).2

end WP.V5.Stage1.JointCarrierArea
