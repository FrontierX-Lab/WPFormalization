import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafLowerCount
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.Accuracy
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.GoodPantsLowerCount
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

/-- Internal source choice of the positive spectral window and trial accuracy
for a fixed finite count cap; ONE support budget precedes all targets and k≤K. -/
theorem source_uniform_capped_pants_lower_count
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (d S t η : ℝ) (hd₀ : 0 < d) (hη : 0 < η) (ht : t < 1/4) (K : ℕ) :
    ∃ T : ℝ,0<T ∧ ∀ (g n k : ℕ) (_hk : k ≤ K) (o : T₀.Orbit g n k)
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
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (_hEnergy : ∀ i, modelEnergy (H.length (κ i)) ≤ t - η),
    ∃ (z : Fin k→ℍ) (hz : ∀ i,z i∈cutOpen l.group F),
      (∀ i,sourceImage B hc l F (z i)=
        (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).point ''
          intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).model) ∧
      (∀ i,Nonempty (SameImageCompletionData (Q (z i) (hz i))
        (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)))) ∧
      (∀ i,ActualBudgetedCutTrial l.group F (z i) (modelEnergy (H.length (κ i))) (trialAccuracy (min (modelEnergy d) η) K) T) ∧
      ((∀ i,InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) (T+1))) →
      Pairwise (fun i j=>Disjoint
        (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) (T+1))
        (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) (T+1))) →
      (k:ENNReal)≤ActualOperator.lowEnergyMeasure l.group hG {e | e.val≤t}) := by
  let b : ℝ := min (modelEnergy d) η
  have hb : 0 < b := (modelEnergy_compact_buffer d t η hd₀ hη).1
  let ζ : ℝ := trialAccuracy b K
  have hζ : 0 < ζ := trialAccuracy_pos b hb K
  obtain ⟨T,hT,hLower⟩ :=
    WP.V5.Stage1.NativePantsBoundaryPeriod.source_uniform_original_pants_leaf_lower_count
      D₀ F₀ stable03 T₀ AC Cuts d S hd₀ ζ hζ
  refine ⟨T,hT,?_⟩
  dsimp only
  intro g n k hk o X κ hκ hB l
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  intro leaf hleaf hWaists hG hnc hEnergy
  have hβ : ∀ i,modelEnergy (H.length (κ i)) ∈ Icc b (t-b) := fun i =>
    (modelEnergy_compact_buffer d t η hd₀ hη).2 _ (hWaists i).1 (hEnergy i)
  have hsmall : Real.sqrt k*(ζ/b)<1 :=
    (trialAccuracy_margin b hb K k hk).trans (by norm_num : (1/2:ℝ)<1)
  exact hLower g n k o X κ hκ hB l leaf hleaf hWaists hG t b ht hb hnc hβ hsmall

end WP.V5.Stage1.GoodPantsLowerCount
