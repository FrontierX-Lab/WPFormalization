import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.Selected

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LeafGenerators
open Set MeasureTheory WP.RandomGeometry WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.LeafNeighborhood
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- Every selected deck lift of an ORIGINAL true pants leaf has projected
physical core area EXACTLY 2pi. It is the original ambient area measure,
transported by the SAME source isometry; no quotient-cover injectivity or
perimeter-to-area inference is used. -/
theorem selected_original_leaf_projected_core_area
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
    (l:SL2Lift (sourceDeck (A.model g n X).surface)) :
    let B:=A.model g n X
    let hc:=AC.complete_domain g n X
    let _:=source_lift_discrete B.surface l
    let _:=source_lift_free B.surface l
    let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀(leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
      (z:Fin k→ℍ)(_hz:∀i,z i∈cutOpen l.group F)
      (_hY:∀i,sourceImage B hc l F (z i)=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
      (C:selectedComponents l.group F z),
      OrbitSurface.area l.group (OrbitSurface.projection l.group '' interior (componentClosure l.group F C.val))=
        ENNReal.ofReal (2*Real.pi) := by
  dsimp only
  intro leaf hleaf z hz hY C
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let _:=source_lift_discrete B.surface l
  let _:=source_lift_free B.surface l
  let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
  obtain ⟨i,w,hw,hC,hWY⟩:=selected_component_source_data B hc l F z hz C
  let Y:=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
    intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model
  have hYw:sourceImage B hc l F w=Y:=hWY.trans (hY i)
  have he:OrbitSurface.projection l.group '' interior (componentClosure l.group F C.val)=
      sourceIsometry B.surface hc l ⁻¹' Y := by
    rw [hC,pieceDomain_interior_eq_component l.group F w hw,←hYw]
    change ambientComponentImage l.group F w=
      sourceIsometry B.surface hc l ⁻¹' (sourceIsometry B.surface hc l '' ambientComponentImage l.group F w)
    exact (preimage_image_eq _ (sourceIsometry B.surface hc l).injective).symm
  rw [he]
  calc
    _=B.surface.area Y:=(sourceIsometry_area B.surface hc l).measure_preimage
      ((Cuts.cut o X κ hκ).piece (leaf i)).image_open.measurableSet.nullMeasurableSet
    _=((Cuts.cut o X κ hκ).piece (leaf i)).model.surface.area univ:=
      (Cuts.region o X κ hκ (leaf i)).area_image
    _= _ :=original_pants_leaf_area A T AC Cuts o X κ hκ i (leaf i) (hleaf i)

end WP.V5.Stage1.LeafGenerators
