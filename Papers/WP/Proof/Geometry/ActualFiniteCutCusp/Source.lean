import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.FiniteGeneration
import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.WholeCusp
import Papers.WP.Proof.Geometry.ActualBoundaryCylinder.Elimination

/-! Actual source consumer on EVERY true native cut. The ordinary source
marking produces finite generation internally before the proper-end input.
The resulting FullFilling intersection property is an OWN conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.FiniteCutCusp
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance cutDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance cutFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
    (Ico 0 (Classes.length l.group a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
  (z:ℍ) (hz:z∈cutOpen l.group F)

include W0 h

/-- No normal finite-generation assumption remains in this source head;
all groups are the computed same original finite-cut groups. -/
theorem actual_cut_cusp_no_primitive (C:Set ((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).surface.Point)
    (hC:IsCuspFillingCylinder (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) C) (beta:((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.Primitive) :
    ¬((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.trace beta⊆C :=
  whole_cusp_no_primitive l.group (source_lift_finite_area B.surface hc l) F hs hd z hz
    (actual_cut_SL_group_fg W0 B hc h l F hs hd z hz) C hC beta

/-- Literal topological FullFilling on EVERY actual finite-cut component
forces intersection with every actual interior primitive. All whole cusp,
disk and physical boundary-cylinder alternatives are genuinely eliminated. -/
theorem actual_cut_fullFilling_intersects_interior
    (alpha beta:((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.Primitive)
    (hFill:FullFilling (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) (IntrinsicBoundary.boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) alpha)
    (hBeta:((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.trace beta⊆intrinsicInterior (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)) :
    ¬Disjoint (((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.trace beta) (((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.trace alpha) :=by
  intro hDisj
  obtain ⟨p,_hp,hSub,hCusp⟩:=WP.V5.Stage1.BoundaryCylinder.fullFilling_disjoint_interior_forces_cusp
    (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) (IntrinsicBoundary.boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) alpha beta hFill hDisj hBeta
  exact actual_cut_cusp_no_primitive W0 B hc h l F hs hd z hz
    (curveComplementComponent (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd) alpha p) hCusp beta hSub

end WP.V5.FiniteCutCusp
