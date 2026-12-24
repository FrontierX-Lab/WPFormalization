import Papers.WP.Proof.Local.AreaRootedClasses.AreaLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- Uniform ACTUAL original surface area, at all original points. No
restriction to a trimmed core, removed cusp tail or cusp event is inserted. -/
def originalAreaRootLaw (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    Measure (A.model g n X).surface.Point :=
  ((A.model g n X).surface.area univ)⁻¹ • (A.model g n X).surface.area

/-- FULL same-source area compatibility transports the original finite
surface root law to the fixed actual quotient root law. -/
theorem originalAreaRootLaw_map (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    (originalAreaRootLaw (A := A) g n X).map (B.pointIsometry g n hs X)=
      areaRootLaw (B.group g n hs X) := by
  have hArea := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at hArea
  rw [originalAreaRootLaw,Measure.map_smul _ hArea.measurable.aemeasurable,hArea.map_eq,
    areaRootLaw,B.area_eq_source]

/-- EXACT original source uniform-area measured-class law, retaining the
original root and FULL physical area. No source-pair Sigma or independently
chosen rooted law is used. -/
theorem surfaceGHPLaw_eq_originalAreaRoot (C : QuotientClassicalGeometry)
    (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    surfaceGHPLaw C (B.cofiniteGroup g n hs X)=
      (originalAreaRootLaw (A := A) g n X).map
        (fun p => toProperGHP (quotientPointedAt C (B.group g n hs X) (B.pointIsometry g n hs X p))) := by
  rw [surfaceGHPLaw_eq_areaRoot]
  change (areaRootLaw (B.group g n hs X)).map
    (fun p : OrbitSurface (B.group g n hs X) => toProperGHP (quotientPointedAt C (B.group g n hs X) p)) = _
  rw [←originalAreaRootLaw_map B g n hs X]
  have hArea := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at hArea
  exact Measure.map_map (measurable_quotientClassAt C (B.group g n hs X)) hArea.measurable

end WP.V5.Local.AreaRootedClasses
