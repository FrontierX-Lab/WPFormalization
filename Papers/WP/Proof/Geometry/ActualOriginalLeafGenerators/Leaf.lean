import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.AtImage
import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Factory
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.ActualNativeCatalogues
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PantsDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LeafGenerators
open WP.RandomGeometry
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.NativePantsBoundaryPeriod WP.V5.Stage1.PantsEndpointPair
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} Psi}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- ONE K before all original surfaces, cuts and true pants leaves.
For ANY supplied chamber with the SAME original physical image, completion,
WHOLE topology/full area, REAL genus, actual end/slot catalogues and original
waist period are all produced internally. No chosen completion or model
trial is substituted for a different original family witness. -/
theorem uniform_original_leaf_frontier_pair
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (R₀:CofiniteSurfaceGroup)(P₀:PeripheralSystem R₀.val 3)(pants₀:ReferencePants R₀ P₀ 0)
    (d S:ℝ)(hd₀:0<d) :
    ∃K:ℝ,0<K ∧ ∀(g n k:ℕ)(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
      (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
      (hB:DeckRegularity (A.model g n X).surface)(l:SL2Lift (sourceDeck (A.model g n X).surface)),
    let B:=A.model g n X
    let hc:=AC.complete_domain g n X
    let _:=source_lift_discrete B.surface l
    let _:=source_lift_free B.surface l
    let F:=cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀(leaf:Fin k→Fin (T.cut o).components)(_hleaf:∀i,PantsLeafData (T.cut o) i (leaf i))
      (i:Fin k)(_hWaist:H.length (κ i)∈Icc d S)(z:ℍ)(_hz:z∈cutOpen l.group F),
      sourceImage B hc l F z=((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model→
      ∀p∈frontier (pieceDomain l.group F z),
      ∃g2 g3:PSL2,Subgroup.closure ({g2,g3}:Set PSL2)=(cutSurface (sourceGroup B.surface hB) l F z).val.group ∧
        (∀g∈({g2,g3}:Set PSL2),IsPrimitiveIn (cutSurface (sourceGroup B.surface hB) l F z).val.group g ∧
          IsAxial g ∧ dist p (g • p)≤K) ∧
        ¬IsCyclic (cutSurface (sourceGroup B.surface hB) l F z).val.group := by
  obtain ⟨K,hK,hPair⟩:=uniform_actual_cut_frontier_pair d S hd₀
  refine ⟨K,hK,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l leaf hleaf i hWaist z hz hY p hp
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let _:=source_lift_discrete B.surface l
  let _:=source_lift_free B.surface l
  let FB:=physicalCut A X κ
  let hsB:=physicalCut_simple A T AC o X κ hκ
  let hdB:=physicalCut_disjoint A T AC o X κ hκ
  let F:=cutClasses B.surface hc B.curves l FB
  let hs:=PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l FB hsB
  let hd:=PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l FB hdB
  obtain ⟨e⟩:=completion_at_original_component_image A T AC Cuts o X κ hκ l (leaf i) z hz hY
  obtain ⟨hpants,_hbLift,_hAreaLift,hb,hArea⟩:=native_pants_whole_dictionary A T AC Cuts o X κ hκ l
    i (leaf i) (hleaf i) z hz hY e
  obtain ⟨hg,Q,bd,hbd⟩:=actual_native_pants_catalogues B hc hB l F hs hd z hz hpants hb hArea
  let j:Fin (OriginalBD.borderedGeometry l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd).boundaries:=⟨0,by rw [hb];omega⟩
  have hperiod:bd.lengths 0=H.length (κ i):=by
    have h0:=hbd j
    rw [Subsingleton.elim (Fin.cast hb j) (0:Fin 1)] at h0
    exact h0.trans (native_leaf_waist_period A T AC Cuts o X κ hκ l leaf hleaf i z hz e j)
  let Gamma:=cutSurface (sourceGroup B.surface hB) l F z
  let lH:=cutLift (sourceGroup B.surface hB) l F z
  exact hPair Gamma lH l.group (source_lift_finite_area B.surface hc l) F hs hd z hz
    (cutLift_group (sourceGroup B.surface hB) l F z).symm
    (native_core_eq B hc hB l F hs hd z hz) Q bd R₀ P₀ pants₀ hg
    (hperiod.symm ▸ hWaist) p hp

end WP.V5.Stage1.LeafGenerators
