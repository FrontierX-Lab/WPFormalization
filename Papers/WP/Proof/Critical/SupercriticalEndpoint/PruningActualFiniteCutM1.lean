import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalM1FromLevels
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCompactRegularLevelComponents

/-! The source form of M.1 on every original pruning cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.External.Classical WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w z

/-- M.1 on the original source cuts and their actual SL lifts. -/
theorem sourceFiniteCutM1_actual
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) :
    SourceFiniteCutM1 A T AC := by
  intro g n r X o f ho l
  let B := A.model g n X
  let hcomplete := AC.complete_domain g n X
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let F₀ := physicalCut A X f
  let F := cutClasses B.surface hcomplete B.curves l F₀
  let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
    B.curves l F₀ (physicalCut_simple A T AC o X f ho)
  let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
    B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
  let hf := source_lift_finite_area B.surface hcomplete l
  change ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F), FiniteCutLemmaM1 l.group hf F hs hd x hx
  intro x hx
  exact finiteCut_m1_of_original_level_components l.group hf F hs hd x hx
    (finiteCut_compactRegularRelativeLevelComponents_actual l.group hf F hs hd x hx)

end WP.V5.EndpointCuts
