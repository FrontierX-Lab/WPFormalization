import Papers.WP.Proof.Spectral.FixedEnergy.IsolatedPantsLowerCount

/-! The actual deterministic exhaustion lower count of Appendix V. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT
namespace WP.V5.Stage1.FixedEnergy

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
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.NativePantsBoundaryPeriod
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- For every compact positive waist interval and positive energy buffer,
one support radius works for all actual finite families of isolated source
pants. Their transplanted states give at least `k-1` positive eigenvalues at
the true buffered threshold, with no restriction on the family size. -/
theorem source_uniform_isolated_pants_lower_count
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (d S : ℝ) (hd₀ : 0 < d) (t η : ℝ) (ht : 0 < t) (ht4 : t < 1 / 4) (hη : 0 < η) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ (g n k : ℕ) (o : T₀.Orbit g n k)
      (X : G.Moduli g n (fun _ => 0)) (κ : Fin k → H.Primitive g n X) (hκ : T₀.orbitMem o X κ)
      (_hB : DeckRegularity (A.model g n X).surface)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀ (leaf : Fin k → Fin (T₀.cut o).components) (_hleaf : ∀ i, PantsLeafData (T₀.cut o) i (leaf i))
      (_hWaists : ∀ i, H.length (κ i) ∈ Icc d S)
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (_hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (_hβ : ∀ i, modelEnergy (H.length (κ i)) ≤ t - η),
    ∃ (z : Fin k → ℍ), (∀ i, z i ∈ cutOpen l.group F) ∧
      (∀ i, sourceImage B hc l F (z i) =
        (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).point ''
          intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ hκ) (leaf i)).model) ∧
      ((∀ i, InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) radius)) →
        Pairwise (fun i j => Disjoint
          (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) radius)
          (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) radius)) →
        ((k - 1 : ℕ) : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ t}) := by
  obtain ⟨T, hT, hTrials⟩ := source_uniform_original_pants_leaf_trials D₀ F₀ stable03 T₀ AC Cuts d S hd₀
    (η / 2) (by positivity)
  refine ⟨T + 1, by linarith, ?_⟩
  dsimp only
  intro g n k o X κ hκ hB l
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  intro leaf hleaf hWaists hG hnc hβ
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  classical
  choose z hz hY hCompletion hTrial using fun i =>
    hTrials g n k o X κ hκ hB l leaf hleaf i (hWaists i)
  refine ⟨z, hz, hY, ?_⟩
  intro hinj hdis
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hc l)⟩
  exact budgeted_isolated_pants_lower_count l.group hG hnc t (η / 2) T ht ht4 (by positivity)
    (fun i => modelEnergy (H.length (κ i))) (fun i => by linarith [hβ i])
    (fun _ => F) z hTrial hinj hdis

end WP.V5.Stage1.FixedEnergy
