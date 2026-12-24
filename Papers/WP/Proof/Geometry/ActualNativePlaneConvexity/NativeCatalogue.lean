import Papers.WP.Proof.Geometry.JointCarrierArea.NativeGraphArea
import Papers.WP.Proof.Geometry.ActualRNRegion.OrbitSpace
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaceConvex
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.JointCarrierArea StrongTrace

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local notation "G" => nativeGraph B hc l s z hz N hN hNon
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "hs" => CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon
local notation "hd" => CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon
local notation "hpoint" => CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- SAME actual native primitive trace in the full original K quotient.
The normal ULift class wrapper is removed; no substitute geodesic is chosen. -/
theorem actual_native_trace_full_orbit (beta : (Q).model.curves.Primitive) :
    J '' (Q).model.curves.trace beta = Classes.trace K beta.down := by
  cases beta with
  | up beta =>
    change (fun p : ULift (Space K C) => p.down.val) ''
      (IntrinsicULift.liftCurves (FiniteCut.primitiveGeometryOfFiniteCut l.group HF F hs hd z hpoint)).trace
        (ULift.up beta) = _
    rw [IntrinsicULift.liftCurves_trace,Set.image_image]
    change Subtype.val '' FiniteCut.finiteCutTrace l.group HF F hs hd z hpoint beta = _
    exact FiniteCut.finiteCutTrace_values l.group HF F hs hd z hpoint beta

/-- The original whole native finite graph is the complete quotient trace
of a TRUE finite set of native primitive classes. This catalogue identifies
SUPPORT SETS ONLY: original edge/slot/dart multiplicities are not replaced. -/
theorem exists_actual_native_cut_catalogue :
    ∃ Fg : Finset (Classes.Primitive K), J '' G = FiniteCut.cutTrace K Fg := by
  obtain ⟨beta,_hbeta,hG⟩ := nativeGraph_eq_finite_trace_union B hc l s z hz N hN hNon
  let Fg : Finset (Classes.Primitive K) := Finset.univ.image (fun gamma : s => (beta gamma).down)
  refine ⟨Fg,?_⟩
  rw [hG,Set.image_iUnion]
  simp_rw [actual_native_trace_full_orbit B hc l s z hz N hN hNon]
  ext p
  constructor
  · intro hp
    obtain ⟨gamma,hp⟩ := mem_iUnion.mp hp
    exact ⟨(beta gamma).down,Finset.mem_image.mpr ⟨gamma,Finset.mem_univ _,rfl⟩,hp⟩
  · rintro ⟨c,hc,hp⟩
    obtain ⟨gamma,_hg,rfl⟩ := Finset.mem_image.mp hc
    exact mem_iUnion.mpr ⟨gamma,hp⟩

end WP.V5.Stage1.NativeFaceConvex
