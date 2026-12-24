import Papers.WP.Proof.Local.TwoCarrierTypedChild.Objects
import Papers.WP.Proof.Local.PhysicalPairCut.Summation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance typedSupportDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedSupportFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))


open WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.PairTypedChild

/-- The original physical pair lies in the SAME true cut at its two
actual component images and the requested literal ordered types.
This is transparent geometric incidence, containing no statistical field. -/
def TypedPhysicalPairInCut (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q):Prop:=
  ∃roots:OrderedRoots B hc l beta kappa hi hs hd M,
    (YZ.1.val=childImage B hc l beta kappa hi hs hd (roots.val 0) ∧
      YZ.2.val=childImage B hc l beta kappa hi hs hd (roots.val 1)) ∧
    Condition (cutData B hc l kappa hi hs hd beta) M k1 k2 typeGenus typeCusps roots.val

/-- Dropping a type filter preserves the SAME actual geometric cut,
not only an abstract association with equal numeric tags. -/
theorem typed_physical_pair_in_cut (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (h:TypedPhysicalPairInCut B hc l beta kappa hi hs hd M k1 k2 typeGenus typeCusps P Q YZ):
    PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ:=by
  obtain ⟨roots,hImages,_hType⟩:=h
  exact ⟨roots,hImages⟩

end WP.V5.Stage1.PairTypedSupport
