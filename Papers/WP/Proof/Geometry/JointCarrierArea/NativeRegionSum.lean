import Papers.WP.Proof.Geometry.JointCarrierArea.NativeGraphArea
import Papers.WP.Proof.Geometry.ActualTraceFillingModels.WholeAlternatives

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.TraceComponents

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "J" => nativeGraph B hc l s z hz N hN hNon

/-- The existing genuine whole graph regions are Borel in their original
intrinsic support, even though they include actual physical boundary slots. -/
theorem tracePiece_measurable (D : NeighborhoodData N)
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D)
    (a : D.rotation.BoundaryCycle N) :
    MeasurableSet (tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  let A := tracePiece B hc l s z hz N hN hNon D hD hC a
  let O : Set (Q).model.surface.Point := Jᶜ
  have ho : IsOpen O := (nativeGraph_compact B hc l s z hz N hN hNon).isClosed.isOpen_compl
  have hpre : MeasurableSet ((Subtype.val : O → (Q).model.surface.Point) ⁻¹' A) :=
    (tracePiece_closed_in_complement B hc l s z hz N hN hNon D hD hC a).measurableSet
  have he : (Subtype.val : O → (Q).model.surface.Point) '' (Subtype.val ⁻¹' A) = A := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a hp⟩,hp,rfl⟩
  change MeasurableSet A
  rw [←he]
  exact ho.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hpre

/-- Exact FINITE whole-component area sum, labelled by the original actual
boundary cycles. It uses intrinsic native-graph nullity, not perimeter. -/
theorem actual_support_area_eq_sum_tracePieces (D : NeighborhoodData N)
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) :
    (Q).model.surface.area univ = ∑ a : D.rotation.BoundaryCycle N,
      (Q).model.surface.area (tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  have hn := nativeGraph_area_zero B hc l s z hz N hN hNon
  have he : (Q).model.surface.area Jᶜ = (Q).model.surface.area univ := by
    rw [Set.compl_eq_univ_sdiff]
    exact measure_sdiff_null hn
  have hd : Pairwise (fun a b => Disjoint
      (tracePiece B hc l s z hz N hN hNon D hD hC a)
      (tracePiece B hc l s z hz N hN hNon D hD hC b)) :=
    tracePiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hC
  calc
    (Q).model.surface.area univ = (Q).model.surface.area Jᶜ := he.symm
    _ = (Q).model.surface.area (⋃ a : D.rotation.BoundaryCycle N,
        tracePiece B hc l s z hz N hN hNon D hD hC a) :=
      congrArg (Q).model.surface.area (tracePiece_iUnion B hc l s z hz N hN hNon D hD hC).symm
    _ = ∑' a : D.rotation.BoundaryCycle N,
        (Q).model.surface.area (tracePiece B hc l s z hz N hN hNon D hD hC a) :=
      measure_iUnion hd (tracePiece_measurable B hc l s z hz N hN hNon D hD hC)
    _ = _ := tsum_fintype _

/-- One TRUE same-network RN supplies all data before the finite area sum
and the EXACT twice-total graph-side weight identity. There is NO per-region
area inequality hidden in a premise; that quantitative divergence step
remains the explicit unfinished source obligation. -/
theorem actual_graph_area_partition
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ∃ D : NeighborhoodData N, ∃ hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model,
      ∃ hC : SpineCollars D,
      ((Q).model.surface.area univ = ∑ a : D.rotation.BoundaryCycle N,
        (Q).model.surface.area (tracePiece B hc l s z hz N hN hNon D hD hC a)) ∧
      (∑ a : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N a, (N.finish d.1-N.start d.1)) =
          2*∑ e : N.Edge, (N.finish e-N.start e) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact ⟨D,hD,hC,actual_support_area_eq_sum_tracePieces B hc l s z hz N hN hNon D hD hC,
    D.rotation.sum_boundary_weights N (fun e => N.finish e-N.start e)⟩

end WP.V5.Stage1.JointCarrierArea
