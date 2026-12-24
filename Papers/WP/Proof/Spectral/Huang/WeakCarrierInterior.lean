import Papers.WP.Proof.Spectral.Huang.WeakCarrierDouble
import Papers.WP.Proof.Spectral.Huang.WeakCarrierLengths
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibreCoreTransport

/-! A filling curve bounds the perimeter of its own marked physical domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral.ActualTraceReview
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1
open WP.V5.Stage1.CoherentLift WP.V5.CutFillingCarrier WP.V5.Stage1.BorderedClassics
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.CompleteFiniteType

private theorem piece_bound
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ a ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    let Q := IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd
    ∀ α : Q.model.curves.Primitive, FullFilling Q.model Q.boundary α →
      boundaryLength Q.boundary ≤ 2 * Q.model.curves.length α := by
  let B := completeBorderedGeometry Δ hf
  let l := completeSourceLift Δ hf
  let hc : B.surface.domain = univ := rfl
  let h : DeckRegularity B.surface :=
    ⟨CollarLifted.actual_sourceDeck_discrete B.surface,
      CollarLifted.actual_sourceDeck_torsionFree B.surface⟩
  exact fun α hα => (weak_sourcePiece_fullFilling_length_bounds B hc h l F hs hd z hz α hα).1

/-- Transport a filling primitive to the cut along the reflection seams. -/
theorem weak_interior_boundary_length (B : BorderedGeometry.{u, v})
    (R : BoundaryRealization B) (ho : (interior B.surface.domain).Nonempty)
    (γ : B.curves.Primitive) (hγ : FullFilling B R γ) :
    boundaryLength R ≤ 2 * B.curves.length γ := by
  obtain ⟨o, ho⟩ := ho
  let l := chosenSourceLift B.surface
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let K := B.surface.domain
  have hi := source_invariant B.surface l
  have hc := B.surface.domain_closed
  have hv := B.surface.domain_convex
  have hgeo := surface_local_boundary B.surface ⟨o, ho⟩
  have hB := physical_boundary_compact B l R
  have hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤ :=
    ne_of_lt ((physical_area_le B l ⟨o, ho⟩).trans_lt (lt_top_iff_ne_top.mpr B.surface.finite_area))
  let Δ := wallEvenSL l.group K o ho
  let := wallEvenSL_discrete l.group K hi hc hv hgeo o ho
  let := wallEvenSL_free l.group K hi hc hv hgeo o ho
  let F := CoreDoubleSeam.seamClasses l.group K hi hc hv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group K hi hc hv hgeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area l.group K hi hc hv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple l.group K hi hc hv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint l.group K hi hc hv hgeo o ho hB
  let Q := IntrinsicBoundary.intrinsicPiece Δ F o hO hE hS hD
  have hM := CoreDoubleSeam.borderedGeometry_surface l.group K hi hc hv hgeo o ho hB hf
  obtain ⟨_, _, hper, hfill⟩ :=
    physical_transfer B l R ⟨o, ho⟩ hgeo hf Q.model Q.boundary hM
  obtain ⟨δ, hδ, hlen⟩ := hfill γ hγ
  exact (hper.trans (piece_bound Δ hE F hS hD o hO δ hδ)).trans_eq (congrArg (2 * ·) hlen)

end WP.V5.Spectral.RecordsProof
