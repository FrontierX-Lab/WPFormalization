import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.MeasurableLowerCount
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.GoodPantsLowerCount
open Set MeasureTheory Filter WP.RandomGeometry
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Task2.CriticalMoving.Joint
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

/-- The preceding real source estimate at the FIXED actual WP random
operator/point measure of the existing main Target. No lift is reselected and
no spin conjugacy or arbitrary eigenvalue enumeration is used. -/
theorem fixed_wp_capped_lower_count_measurable_half_envelope
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (MI : MirzakhaniIntegration G H T₀)
    (hGraph : SourceGraphCertificates W₀) (R : SpectralClassicalRegularity W₀ hGraph)
    (d S t η : ℝ) (hd : 0 < d) (hη : 0 < η) (ht : t < 1/4) (K : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∃ E : (g:ℕ) → Set (G.Moduli g (n g) (fun _=>0)), ∀ᶠ g in atTop,
        MeasurableSet (E g) ∧
        (wpProbability G g (n g)) (E g) ≤ ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0)), X ∉ E g →
        let l := sourceLift W₀ g (n g) hs X
        ∀ (k:ℕ) (_hk:k≤K) (o:T₀.Orbit g (n g) k)
          (κ:Fin k→H.Primitive g (n g) X) (_hκ:T₀.orbitMem o X κ)
          (_hB:DeckRegularity (A.model g (n g) X).surface)
          (leaf:Fin k→Fin (T₀.cut o).components)
          (_hleaf:∀i,PantsLeafData (T₀.cut o) i (leaf i))
          (_hWaists:∀i,H.length (κ i)∈Icc d S)
          (_hnc:¬IsCompact (univ:Set (ActualPDE.Surface l.group)))
          (_hEnergy:∀i,modelEnergy (H.length (κ i))≤t-η),
          (k:ENNReal)≤(actualLowPoint (literalFamily W₀ hGraph g (n g) hs)
            (R.lowCounting g (n g) hs) X).toMeasure {e|e.val≤t} := by
  obtain ⟨C,hC,hEvents⟩ := source_capped_lower_count_measurable_half_envelope D₀ F₀ T₀ AC Cuts MI
    d S t η hd hη ht K c hc
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨E,hE⟩ := hEvents n hn
  refine ⟨E,hE.mono ?_⟩
  intro g hg
  refine ⟨hg.1,hg.2.1,?_⟩
  intro hs X hX
  dsimp only
  intro k hk o κ hκ hB leaf hleaf hWaists hnc hEnergy
  change (k:ENNReal) ≤ ActualOperator.lowEnergyMeasure
    (sourceLift W₀ g (n g) hs X).group (hGraph g (n g) hs X) {e|e.val≤t}
  exact hg.2.2 X hX (sourceLift W₀ g (n g) hs X) k hk o κ hκ hB
    leaf hleaf hWaists (hGraph g (n g) hs X) hnc hEnergy

end WP.V5.Stage1.GoodPantsLowerCount
