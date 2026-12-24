import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Source
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.FullPromotion
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.CoherentIntrinsicTransport.SourceAxis

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

/-- The actual original ambient primitive associated to any true native
core axis. The primitive root and its full period were already proved;
this map uses the genuine original class equivalence. -/
def ambientPrimitive (o : ℍ) (ho : o ∈ interior C)
    (u : PrimitiveAxis (DeckGroup Γ) univ) : B.curves.Primitive :=
  (CoherentLift.primitiveEquiv B.surface hc B.curves l).symm
    (Classes.classOf l.group (BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho u))

theorem ambientPrimitive_length (o : ℍ) (ho : o ∈ interior C)
    (u : PrimitiveAxis (DeckGroup Γ) univ) :
    B.curves.length (ambientPrimitive B hc l s z hz o ho u) = u.period := by
  unfold ambientPrimitive
  rw [IntrinsicTransport.primitiveEquiv_inverse_length, Classes.length_classOf]
  rfl

/-- Every genuine native physical-boundary primitive becomes a SIMPLE
original ambient primitive on its exact full physical period. -/
theorem ambientPrimitive_simple (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) :
    SimpleTrace B (ambientPrimitive B hc l s z hz o ho u) := by
  let a := BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho u
  let c := Classes.classOf l.group a
  let e := CoherentLift.primitiveEquiv B.surface hc B.curves l
  have hSource := boundary_axis_original_injOn B hc l s z hz o ho hgeo u hu
  have hraw : Set.InjOn (OrbitSurface.projection l.group ∘ a.axis) (Ico 0 a.period) := by
    intro r hr t ht he
    apply hSource hr ht
    exact congrArg (CoherentLift.sourceIsometry B.surface hc l) he
  have hrel : conjugateOrInverse a.deck (Classes.representative l.group c).deck := by
    apply (Classes.class_eq_iff l.group a (Classes.representative l.group c)).mp
    exact (Classes.class_representative l.group c).symm
  have hchosen := (PrimitiveTransport.rawAxis_injOn_iff_of_relation l.group a
    (Classes.representative l.group c) hrel).mp hraw
  apply (PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
    (ambientPrimitive B hc l s z hz o ho u)).mpr
  change Set.InjOn (OrbitSurface.projection l.group ∘
    (Classes.representative l.group (e (e.symm c))).axis)
      (Ico 0 (Classes.length l.group (e (e.symm c))))
  simpa only [Equiv.apply_symm_apply, Classes.length] using hchosen

/-- The actual original representative is related on ALL real parameters,
with its genuine phase and possible orientation reversal retained. -/
theorem ambientPrimitive_axis_map (o : ℍ) (ho : o ∈ interior C)
    (u : PrimitiveAxis (DeckGroup Γ) univ) :
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      B.surface.project (u.axis t) = curveParam B
        (ambientPrimitive B hc l s z hz o ho u)
        (if reverse then phase - t else phase + t) := by
  let a := BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho u
  let c := Classes.classOf l.group a
  have hrel : conjugateOrInverse a.deck (Classes.representative l.group c).deck := by
    apply (Classes.class_eq_iff l.group a (Classes.representative l.group c)).mp
    exact (Classes.class_representative l.group c).symm
  obtain ⟨p, r, hP⟩ := FiniteCut.IntrinsicBoundary.projectedAxes_parameter_map l.group a
    (Classes.representative l.group c) hrel
  obtain ⟨q, b, hQ⟩ := IntrinsicTransport.primitiveEquiv_inverse_axis_map B.surface hc B.curves l c
  obtain ⟨d, v, hd⟩ := IntrinsicTransport.affine_phase_compose p q r b
  refine ⟨d, v, fun t => ?_⟩
  have hStart : B.surface.project (u.axis t) =
      CoherentLift.sourceIsometry B.surface hc l (OrbitSurface.projection l.group (a.axis t)) := rfl
  rw [hStart, hP, hQ]
  exact congrArg (fun x => curveParam B (ambientPrimitive B hc l s z hz o ho u) x) (hd t)

end WP.V5.Stage1.CoreAmbientBoundary
