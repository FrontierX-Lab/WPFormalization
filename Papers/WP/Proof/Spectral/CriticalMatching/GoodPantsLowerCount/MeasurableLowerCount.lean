import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.CappedLowerCount
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Pure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.GoodPantsLowerCount
open Set MeasureTheory Filter WP.RandomGeometry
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
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- A genuine source bad-event estimate supplies the missing geometry for
all capped actual spectral lower counts, at the SAME supplied coherent lift.
The measurable event is constructed internally; no error/law/geometry field
is assumed. Closed finite prefixes are allowed by the eventual conclusion. -/
theorem source_capped_lower_count_measurable_half_envelope
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (MI : MirzakhaniIntegration G H T₀)
    (d S t η : ℝ) (hd : 0 < d) (hη : 0 < η) (ht : t < 1/4) (K : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∃ E : (g:ℕ) → Set (G.Moduli g (n g) (fun _=>0)), ∀ᶠ g in atTop,
        MeasurableSet (E g) ∧
        (wpProbability G g (n g)) (E g) ≤ ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀ X : G.Moduli g (n g) (fun _=>0), X ∉ E g →
        let B := A.model g (n g) X
        let _hcB := AC.complete_domain g (n g) X
        ∀ l : SL2Lift (sourceDeck B.surface),
        let _ := source_lift_discrete B.surface l
        let _ := source_lift_free B.surface l
        ∀ (k:ℕ) (_hk:k≤K) (o:T₀.Orbit g (n g) k)
          (κ:Fin k→H.Primitive g (n g) X) (_hκ:T₀.orbitMem o X κ)
          (_hB:DeckRegularity B.surface)
          (leaf:Fin k→Fin (T₀.cut o).components)
          (_hleaf:∀i,PantsLeafData (T₀.cut o) i (leaf i))
          (_hWaists:∀i,H.length (κ i)∈Icc d S)
          (hG:GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
          (_hnc:¬IsCompact (univ:Set (ActualPDE.Surface l.group)))
          (_hEnergy:∀i,modelEnergy (H.length (κ i))≤t-η),
          (k:ENNReal)≤ActualOperator.lowEnergyMeasure l.group hG {e|e.val≤t} := by
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  obtain ⟨T,hT,hLower⟩ := source_uniform_capped_pants_lower_count D₀ F₀ hs03 T₀ AC Cuts
    d S t η hd hη ht K
  obtain ⟨C,hC,hEvents⟩ :=
    WP.V5.Stage1.PurePantsNeighborhood.original_leaf_neighborhood_measurable_half_envelope_all_lifts
      A T₀ AC Cuts W₀ D₀ MI d S (T+1) hd (by linarith) c hc
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨E,hE⟩ := hEvents n hn
  refine ⟨E,hE.mono ?_⟩
  intro g hg
  refine ⟨hg.1,hg.2.1,?_⟩
  intro X hX
  dsimp only
  intro l k hk o κ hκ hB leaf hleaf hWaists hG hnc hEnergy
  let B := A.model g (n g) X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  obtain ⟨z,hz,hY,he,hTrials,hCount⟩ :=
    hLower g (n g) k hk o X κ hκ hB l leaf hleaf hWaists hG hnc hEnergy
  have hJoint := hg.2.2 X hX l k o κ hκ hB leaf hleaf hWaists z hz hY
  let F := cutClasses B.surface (AC.complete_domain g (n g) X) B.curves l (physicalCut A X κ)
  have hGeom := (joint_projection_injective_iff l.group (fun _:Fin k=>F) z (fun _=>T+1)).mp hJoint
  exact hCount hGeom.1 hGeom.2

end WP.V5.Stage1.GoodPantsLowerCount
