import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafTrials
import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedLowerCount.BudgetedCutLowerCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Stage1.CriticalMatching
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.BudgetedLowerCount WP.V5.Stage1.CutNeighborhood
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- Original physical pants leaves give a literal actual `(0,t]` spectral
lower count on their SAME good intrinsic neighborhoods. Native completion,
period, all trial states and finite window dimension are produced internally;
no spectral/count match or trial/error law is a premise. ONE budget is fixed
before all source surfaces and finite families. -/
theorem source_uniform_original_pants_leaf_lower_count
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
    ∀ (leaf : Fin k→Fin (T₀.cut o).components) (_hleaf : ∀ i,PantsLeafData (T₀.cut o) i (leaf i))
      (_hWaists : ∀ i,H.length (κ i)∈Icc d S)
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (t b : ℝ) (_ht : t<1/4) (_hb : 0<b)
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (_hβ : ∀ i,modelEnergy (H.length (κ i))∈Icc b (t-b))
      (_hsmall : Real.sqrt k*(ζ/b)<1),
    ∃ (z : Fin k→ℍ) (hz : ∀ i,z i∈cutOpen l.group F),
      (∀ i,sourceImage B hc l F (z i)=
        (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).point ''
          intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).model) ∧
      (∀ i,Nonempty (SameImageCompletionData (Q (z i) (hz i))
        (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)))) ∧
      (∀ i,ActualBudgetedCutTrial l.group F (z i) (modelEnergy (H.length (κ i))) ζ T) ∧
      ((∀ i,InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) (T+1))) →
      Pairwise (fun i j=>Disjoint
        (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) (T+1))
        (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) (T+1))) →
      (k:ENNReal)≤ActualOperator.lowEnergyMeasure l.group hG {e | e.val≤t}) := by
  obtain ⟨T,hT,hTrials⟩ := source_uniform_original_pants_leaf_trials D₀ F₀ stable03 T₀ AC Cuts d S hd₀ ζ hζ
  refine ⟨T,hT,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  intro leaf hleaf hWaists hG t b ht hb hnc hβ hsmall
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  classical
  choose z hz hY he hTrial using fun i=>hTrials g n k o X κ hκ hB l leaf hleaf i (hWaists i)
  refine ⟨z,hz,hY,he,hTrial,?_⟩
  intro hinj hdis
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hc l)⟩
  let _ : FiniteDimensional ℂ (actualWindowSpace l.group hG t) := actualWindowSpace_finite l.group hG t
  have hN := budgeted_cut_spectral_lower_count l.group hG t b ζ T ht hb hζ.le hnc
    (fun i=>modelEnergy (H.length (κ i))) hβ (fun _=>F) z hTrial hinj hdis hsmall
  rw [actualLowMeasure_window_eq_finrank l.group hG t]
  exact_mod_cast hN

end WP.V5.Stage1.NativePantsBoundaryPeriod
