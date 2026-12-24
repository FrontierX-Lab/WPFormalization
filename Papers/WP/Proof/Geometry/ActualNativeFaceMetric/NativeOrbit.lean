import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.PlanarLift
import Papers.WP.Proof.Geometry.ActualRNRegion.OrbitSpace
import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaceMetric
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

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
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The SAME native full-orbit map is an actual isometry into its own
complete subgroup quotient. Only the original closed subspace and ULift
are forgotten. No ambient B metric is substituted for the native metric. -/
theorem actual_full_orbit_isometry : Isometry J := by
  exact Isometry.of_dist_eq (fun p q => rfl)

/-- The native point really lands in the literal closed orbit image. -/
theorem actual_full_orbit_mem_domain (p : (Q).model.surface.Point) :
    J p ∈ imageDomain K C := by
  exact (RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon p).property

/-- The true partial source domain, with no replacement by univ. -/
theorem actual_native_domain : (Q).model.surface.domain = C := by
  rw [CorePI1.actualCorePiece_as_sourceCut B hc l s z hz N hN hNon]
  rfl

/-- The SAME actual native area is the restriction of the complete native
K quotient area. This exact measure identity holds for every set and does
not assume a desired component bound or a new area companion. -/
theorem actual_native_area_eq_orbit_image (A : Set (Q).model.surface.Point) :
    (Q).model.surface.area A = OrbitSurface.area K (J '' A) := by
  change IntrinsicULift.liftArea (canonicalArea K C) A =
    OrbitSurface.area K ((fun p => p.down.val) '' A)
  have he : ULift.up '' (ULift.down '' A) = A := by
    ext p
    constructor
    · rintro ⟨q,⟨p',hp',rfl⟩,hqp⟩
      simpa only [ULift.up_down] using hqp ▸ hp'
    · intro hp
      exact ⟨p.down,⟨p,hp,rfl⟩,ULift.up_down p⟩
  calc
    _ = IntrinsicULift.liftArea (canonicalArea K C) (ULift.up '' (ULift.down '' A)) :=
      congrArg (IntrinsicULift.liftArea (canonicalArea K C)) he.symm
    _ = canonicalArea K C (ULift.down '' A) := IntrinsicULift.liftArea_image _ _
    _ = OrbitSurface.area K (Subtype.val '' (ULift.down '' A)) :=
      canonicalArea_apply K C (FiniteCut.pieceDomain_invariant l.group F z)
        (FiniteCut.pieceDomain_closed l.group F z) _
    _ = _ := by rw [image_image];rfl

end WP.V5.Stage1.NativeFaceMetric
