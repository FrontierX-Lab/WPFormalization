import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Coordinates
import Papers.WP.Proof.Local.CoreSL.BoundaryFactory

/-! Produce every physical boundary circle in the ACTUAL native factory
ordering, rather than merely producing some directory of the same cardinality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.NativeCoordinates
open WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain IntrinsicBoundary OriginalBD
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance boundaryLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance boundaryLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
    (Ico 0 (Classes.length l.group a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
  (z:ℍ) (hz:z∈cutOpen l.group F)

/-- The inherited real subgroup is definitionally the computed pieceGroup. -/
def componentLift : SL2Lift (cutSurface (sourceGroup B.surface h) l F z).val.group :=
  withNativeGroup _ (cutLift (sourceGroup B.surface h) l F z) (pieceGroup l.group F z)
    (cutLift_group (sourceGroup B.surface h) l F z).symm

/-- Keep the original factory's physical boundary ordering. -/
def boundaryOrder : Fin (borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).boundaries ≃
    Fin (cutBoundaryCount l.group F z) :=
  (physicalIndex l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).trans
    (cutBoundaryIndex l.group F hs hd z hz).symm

/-- Complete actual PSL boundary system in that original physical order. -/
def nativeBoundary : BoundarySystem (cutSurface (sourceGroup B.surface h) l F z)
    (borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).boundaries := by
  let lH:=componentLift B h l F z
  letI : IsCancelSMul lH.group ℍ:=inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)
  let r:=fun j=>cutBoundaryAxis l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j)
  let hfr:=fun j=>cutBoundaryAxis_frontier l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j)
  refine boundarySystemOfSL _ lH (pieceDomain l.group F z)
    (native_core_eq B hc h l F hs hd z hz) r hfr ?_ ?_
  · exact (cutPhysicalPoint_bijective l.group F hs hd z hz).comp
      (boundaryOrder B hc l F hs hd z hz).bijective
  · intro j p
    exact cutPhysicalPoint_trace l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j) p

/-- Each chosen boundary axis is the native representative of the VERY SAME
physical boundary primitive class; all formal sides, including loops, survive. -/
theorem boundaryAxis_class (j:Fin (borderedGeometry l.group F z hz
    (source_lift_finite_area B.surface hc l) hs hd).boundaries) :
    cutBoundaryClass l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j)=
      componentPrimitive l.group F z hz hs hd
        (physicalIndex l.group F z hz (source_lift_finite_area B.surface hc l) hs hd j) := by
  unfold cutBoundaryClass boundaryOrder
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]

/-- Exact physical periods in the original factory boundary order. -/
theorem nativeBoundary_lengths (j:Fin (borderedGeometry l.group F z hz
    (source_lift_finite_area B.surface hc l) hs hd).boundaries) :
    (nativeBoundary B hc h l F hs hd z hz).lengths j=
      (borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curves.length
        ((boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curve j) := by
  change (cutBoundaryAxis l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j)).period=_
  unfold cutBoundaryAxis
  rw [boundaryAxis_class B hc l F hs hd z hz j]
  rfl
end WP.V5.CutComponentFamily
