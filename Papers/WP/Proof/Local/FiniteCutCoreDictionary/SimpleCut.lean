import Papers.WP.Proof.Local.CoreSL.PSLCut
import Papers.WP.Proof.Local.CutNielsen.Classical
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The SAME actual finite simple/disjoint source cut is a genuine PSL cut.
No WP, support, bound, selector or cut-genus conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutCoreDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.SupportCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (F:Finset B.curves.Primitive)

include hc

/-- Actual source traces, complete periods and both original distinct class
labels produce every clause of the existing IsSimpleCut predicate. -/
theorem sourceCut_isSimple
    (hs:∀c∈F,SimpleTrace B c)
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d)) :
    IsSimpleCut (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F) := by
  constructor
  · intro i a ha b hb he
    let gamma:=(F.equivFin.symm i).val
    apply hs gamma (F.equivFin.symm i).property ha hb
    change B.surface.project ((B.curves.representative gamma).axis a)=
      B.surface.project ((B.curves.representative gamma).axis b)
    have hh:=congrArg (quotientToSource B.surface hc h) he
    rw [quotientToSource_projection,quotientToSource_projection] at hh
    exact hh
  · intro i j hne
    let ci:=(F.equivFin.symm i).val
    let cj:=(F.equivFin.symm j).val
    have hij:ci≠cj:=by
      intro he
      exact hne ((F.equivFin.symm).injective (Subtype.ext he))
    have hi:ci∈F:=(F.equivFin.symm i).property
    have hj:cj∈F:=(F.equivFin.symm j).property
    change Disjoint (pslAxisTrace (sourceGroup B.surface h) (sourceCurveAxis B.surface B.curves h ci))
      (pslAxisTrace (sourceGroup B.surface h) (sourceCurveAxis B.surface B.curves h cj))
    rw [←sourceRead_trace B.surface hc h B.curves ci,←sourceRead_trace B.surface hc h B.curves cj]
    exact (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).mpr (hd ci hi cj hj hij)
end WP.V5.CutCoreDictionary
