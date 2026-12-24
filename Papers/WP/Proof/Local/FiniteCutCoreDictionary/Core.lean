import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Stabilizers
import Papers.WP.Proof.Local.CoreSL.NativeCore

/-! The core-domain compatibility is a CONCLUSION for the actual computed
finite-cut component. Only the existing ordinary cut/Nielsen theorem is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutCoreDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CoreCover
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) (F:Finset B.curves.Primitive)
local instance coreLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance coreLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (hs:∀c∈F,SimpleTrace B c)
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group (cutClasses B.surface hc B.curves l F))

include hs hd hz

/-- SAME actual cut stabilizer, SAME H2 component and inherited coherent
lift. No core/domain/isometry/area identity is an added hypothesis. -/
theorem source_core_eq :
    FiniteCut.pieceDomain l.group (cutClasses B.surface hc B.curves l F) z=
      coreDomain (cutSurface (sourceGroup B.surface h) l
        (cutClasses B.surface hc B.curves l F) z).val.group := by
  let Gamma:=sourceGroup B.surface h
  let cut:=sourceCutAxes B.surface B.curves h F
  let c:=sourceVertex B hc h l F z hz
  have hQ:QuotientGeometrySpecification (componentSurface Gamma cut c):=by
    rw [←source_cutSurface_eq B hc h l F z hz]
    exact quotientGeometrySpecification_of_lift _
      (cutLift Gamma l (cutClasses B.surface hc B.curves l F) z)
  have he:=Classical.finite_area_cut_core Gamma cut
    (sourceCut_isSimple B hc h F hs hd) c (source_cofinite B.surface hc h l)
    (quotientGeometrySpecification_of_lift Gamma l) hQ
  rw [source_domain_eq B hc h l F z hz,source_cutSurface_eq B hc h l F z hz]
  exact he.1.symm
end WP.V5.CutCoreDictionary
