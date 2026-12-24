import Papers.WP.Proof.Local.FiniteCutCoreDictionary.NativeCut
import Papers.WP.Proof.Local.NativeCoreCoordinates.FiniteCut
import Papers.WP.Proof.Local.NativeCoreCoordinates.UniverseLift

/-! Full native core coordinates for the existing actual finite-cut factory,
with all group/domain compatibility proved for the GIVEN cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v uLift
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutCoreDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.CoreSL WP.V5.Local.CoreCover WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.NativeCoordinates
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance coordinateLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance coordinateLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
    (Ico 0 (Classes.length l.group a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
  (z:ℍ) (hz:z∈cutOpen l.group F)

/-- Construct the ENTIRE existing CoreCoordinateRealization: actual point
metric, physical area, projection, core and deck dictionaries.
The complete component quotient is not required to have finite area. -/
def nativeCutCoreCoordinates : CoreCoordinateRealization
    (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz)
    (cutSurface (sourceGroup B.surface h) l F z) := by
  let Gamma:=cutSurface (sourceGroup B.surface h) l F z
  let lH:=cutLift (sourceGroup B.surface h) l F z
  exact finiteCutCoreCoordinates Gamma lH (quotientGeometrySpecification_of_lift Gamma lH)
    l.group (source_lift_finite_area B.surface hc l) F hs hd z hz
    (cutLift_group (sourceGroup B.surface h) l F z).symm
    (native_core_eq B hc h l F hs hd z hz)

/-- The same construction on the actual source universe lift, with its
original pushed-forward area measure; no substitute measure is chosen. -/
def liftedNativeCutCoreCoordinates : CoreCoordinateRealization
    (WP.V5.Stage1.IntrinsicULift.liftSurface.{uLift}
      (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz))
    (cutSurface (sourceGroup B.surface h) l F z) :=
  liftCoreCoordinates (nativeCutCoreCoordinates B hc h l F hs hd z hz)

/-- The literal native source deck is its computed effective cut subgroup. -/
theorem nativeCut_sourceDeck :
    sourceDeck (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz)=
      (cutSurface (sourceGroup B.surface h) l F z).val.group :=
  actual_sourceDeck (sourceGroup B.surface h) l F z
    (source_lift_finite_area B.surface hc l) hs hd hz

include h

/-- The SAME source domain is now proved to be its own effective Nielsen
core. This discharges the former hCore input to source-facing consumers. -/
theorem nativeCut_source_core :
    (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz).domain=
      coreDomain (sourceDeck
        (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz)) := by
  rw [nativeCut_sourceDeck B hc h l F hs hd z hz,finiteCutQuotientSurface_domain]
  exact native_core_eq B hc h l F hs hd z hz
end WP.V5.CutCoreDictionary
