import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.UniformActualNativeTrials
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PantsDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.ModelCoreBudget
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- ONE budget before all original surfaces, cuts and physical pants leaves.
Actual completion, WHOLE native topology/area, true genus/cusps, complete
catalogues, inherited core/group and the SAME original waist period are all
supplied internally. The output is the literal raw cut-quotient trial at the
original energy; random neighborhood geometry and spectral matching are not
assumed or concluded here. -/
theorem source_uniform_original_pants_leaf_trials
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (d S : ℝ) (hd₀ : 0<d) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ T : ℝ,0<T ∧ ∀ (g n k : ℕ) (o : T₀.Orbit g n k)
      (X : G.Moduli g n (fun _=>0)) (κ : Fin k→H.Primitive g n X) (hκ : T₀.orbitMem o X κ)
      (_hB : DeckRegularity (A.model g n X).surface)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let FB := physicalCut A X κ
    let F := cutClasses B.surface hc B.curves l FB
    let Q := sourceFiniteCutPiece B hc l FB (physicalCut_simple A T₀ AC o X κ hκ)
      (physicalCut_disjoint A T₀ AC o X κ hκ)
    ∀ (leaf : Fin k→Fin (T₀.cut o).components)
      (_hleaf : ∀ i,PantsLeafData (T₀.cut o) i (leaf i))
      (i : Fin k) (_hWaist : H.length (κ i)∈Icc d S),
      ∃ (z : ℍ) (hz : z∈cutOpen l.group F),
        sourceImage B hc l F z=
          (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).point ''
            intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).model ∧
        Nonempty (SameImageCompletionData (Q z hz)
          (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i))) ∧
        ActualBudgetedCutTrial l.group F z (modelEnergy (H.length (κ i))) ζ T := by
  obtain ⟨T,hT,hTrials⟩ := source_uniform_actual_native_pants_trials D₀ F₀ stable03 d S hd₀ ζ hζ
  refine ⟨T,hT,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l leaf hleaf i hWaist
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let FB := physicalCut A X κ
  let hsB := physicalCut_simple A T₀ AC o X κ hκ
  let hdB := physicalCut_disjoint A T₀ AC o X κ hκ
  let F := cutClasses B.surface hc B.curves l FB
  let hs := mappedFiniteCut_simple B.surface hc B.curves l FB hsB
  let hd := mappedFiniteCut_disjoint B.surface hc B.curves l FB hdB
  obtain ⟨z,hz,hY,⟨e⟩⟩ := exists_original_component_native_completion A T₀ AC Cuts o X κ hκ l (leaf i)
  obtain ⟨hp,_hbLift,_hAreaLift,hb,hArea⟩ := native_pants_whole_dictionary A T₀ AC Cuts o X κ hκ l
    i (leaf i) (hleaf i) z hz hY e
  let j : Fin (OriginalBD.borderedGeometry l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd).boundaries := ⟨0,by rw [hb];omega⟩
  have hperiod : (OriginalBD.borderedGeometry l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd).curves.length
        ((boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curve j)=
        H.length (κ i) := by
    exact native_leaf_waist_period A T₀ AC Cuts o X κ hκ l leaf hleaf i z hz e j
  have out := hTrials B hc hB l F hs hd z hz hp hb hArea j (hperiod.symm ▸ hWaist)
  refine ⟨z,hz,hY,⟨e⟩,?_⟩
  rw [hperiod] at out
  exact out

end WP.V5.Stage1.NativePantsBoundaryPeriod
