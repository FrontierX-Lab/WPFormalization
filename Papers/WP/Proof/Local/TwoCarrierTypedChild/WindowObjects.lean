import Papers.WP.Proof.Local.TwoCarrierTypedChild.Objects
import Papers.WP.Proof.Local.GlobalPairWindows.AllWindows

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedChild
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

/-- The literal fixed-type contribution in an ORIGINAL ordered curve
Window. Types are read from its computed true cut; the two native
component fibres and their shared physical cut are unchanged. -/
def typedWindowPairSum (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)
    (s:WP.V5.Stage1.GlobalPairWindows.AllWindows B W):ℝ≥0∞:=
  ∑roots:Fin 2→Fin (descriptor B hc l beta s.2).components,
    if Condition (descriptor B hc l beta s.2) M k1 k2 typeGenus typeCusps roots then
      actualFibre R j f (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2)
        (nativeTuple_simple B hc l s.2) (nativeTuple_disjoint B hc l s.2) beta (roots 0))*
      actualFibre S k q (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2)
        (nativeTuple_simple B hc l s.2) (nativeTuple_disjoint B hc l s.2) beta (roots 1)) else 0

end WP.V5.Stage1.PairTypedChild
