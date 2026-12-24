import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedCuspidalExclusion.ActualCut
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.CappedLowerCount
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Pure
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
namespace WP.V5.Stage1.BudgetedCuspidalExclusion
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
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.BudgetedLowerCount WP.V5.Stage1.CutNeighborhood
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- The source geometric event and uniform model trials are supplied
internally for the FIXED original WP operator and cusp atlas. On this event,
any capped physical pants catalogue whose cardinality equals the full low
spectral dimension forces zero cuspidal multiplicity. The dimension equality
is still the paper's deterministic condition, not an assumed count law. -/
theorem fixed_wp_capped_cuspidal_exclusion_measurable_half_envelope
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily)
    (T₀ : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T₀)
    (Cuts : ActualCutRealizationData A T₀ AC.complete_domain)
    (MI : MirzakhaniIntegration G H T₀)
    (hGraph : SourceGraphCertificates W₀)
    (d S t η : ℝ) (hd : 0<d) (hη : 0<η) (ht : t<1/4) (K : ℕ)
    (c : ℝ) (hc : 0<c) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ→ℕ,
      Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∃ E : (g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)),∀ᶠg in atTop,
        MeasurableSet (E g) ∧
        (wpProbability G g (n g)) (E g)≤ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0)),X∉E g →
        let l:=sourceLift W₀ g (n g) hs X
        ∀ (k:ℕ) (_hk:k≤K) (o:T₀.Orbit g (n g) k)
          (κ:Fin k→H.Primitive g (n g) X) (_hκ:T₀.orbitMem o X κ)
          (_hB:DeckRegularity (A.model g (n g) X).surface)
          (leaf:Fin k→Fin (T₀.cut o).components)
          (_hleaf:∀i,PantsLeafData (T₀.cut o) i (leaf i))
          (_hWaists:∀i,H.length (κ i)∈Icc d S)
          (_hnc:¬IsCompact (univ:Set (ActualPDE.Surface l.group)))
          (_hEnergy:∀i,modelEnergy (H.length (κ i))≤t-η)
          (_hdim:Module.finrank ℂ (actualWindowSpace l.group (hGraph g (n g) hs X) t)=k),
          Cusps.cuspidalLowMeasure ((literalCuspData W₀ hGraph).atlas g (n g) hs X)
            (hGraph g (n g) hs X) {e|e.val≤t}=0 := by
  have hs03 : WP.Stable 0 3:=by norm_num [WP.Stable]
  obtain ⟨T,hT,hLower⟩:=source_uniform_capped_pants_lower_count D₀ F₀ hs03 T₀ AC Cuts
    d S t η hd hη ht K
  obtain ⟨C,hC,hEvents⟩:=
    WP.V5.Stage1.PurePantsNeighborhood.original_leaf_neighborhood_measurable_half_envelope_all_lifts
      A T₀ AC Cuts W₀ D₀ MI d S (T+1) hd (by linarith) c hc
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨E,hE⟩:=hEvents n hn
  refine ⟨E,hE.mono ?_⟩
  intro g hg
  refine ⟨hg.1,hg.2.1,?_⟩
  intro hs X hX
  dsimp only
  intro k hk o κ hκ hB leaf hleaf hWaists hnc hEnergy hdim
  let l:=sourceLift W₀ g (n g) hs X
  let B:=A.model g (n g) X
  let _:=source_lift_discrete B.surface l
  let _:=source_lift_free B.surface l
  let _ : FiniteDimensional ℂ (actualWindowSpace l.group (hGraph g (n g) hs X) t):=
    actualWindowSpace_finite l.group (hGraph g (n g) hs X) t
  obtain ⟨z,hz,hY,_he,hTrials,_hCount⟩:=
    hLower g (n g) k hk o X κ hκ hB l leaf hleaf hWaists (hGraph g (n g) hs X) hnc hEnergy
  have hJoint:=hg.2.2 X hX l k o κ hκ hB leaf hleaf hWaists z hz hY
  let F:=cutClasses B.surface (AC.complete_domain g (n g) X) B.curves l (physicalCut A X κ)
  have hGeom:=(joint_projection_injective_iff l.group (fun _:Fin k=>F) z (fun _=>T+1)).mp hJoint
  let b:ℝ:=min (modelEnergy d) η
  have hb:0<b:=(modelEnergy_compact_buffer d t η hd hη).1
  have hβ:∀i,modelEnergy (H.length (κ i))∈Icc b (t-b):=fun i=>
    (modelEnergy_compact_buffer d t η hd hη).2 _ (hWaists i).1 (hEnergy i)
  have hζ:0≤trialAccuracy b K:=(trialAccuracy_pos b hb K).le
  have hsmall:Real.sqrt k*(trialAccuracy b K/b)<1:=
    (trialAccuracy_margin b hb K k hk).trans (by norm_num : (1/2:ℝ)<1)
  let _ : DiscreteTopology ((W₀.typeData g (n g) hs).sourceCusps X).lift.group :=
    sourceLift_discrete W₀ g (n g) hs X
  let _ : IsCancelSMul ((W₀.typeData g (n g) hs).sourceCusps X).lift.group ℍ :=
    sourceLift_free W₀ g (n g) hs X
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea ((W₀.typeData g (n g) hs).sourceCusps X).lift.group) :=
    sourceLift_finiteArea W₀ g (n g) hs X
  let _ : FiniteDimensional ℂ (actualWindowSpace
      ((W₀.typeData g (n g) hs).sourceCusps X).lift.group (hGraph g (n g) hs X) t) :=
    actualWindowSpace_finite _ (hGraph g (n g) hs X) t
  exact budgeted_cut_cuspidal_window_zero (B₀.group g (n g) hs X)
    ((W₀.typeData g (n g) hs).sourceCusps X) (hGraph g (n g) hs X)
    t b (trialAccuracy b K) T ht hb hζ hnc (fun i=>modelEnergy (H.length (κ i))) hβ
    (fun _=>F) z hz hTrials hGeom.1 hGeom.2 hdim hsmall

end WP.V5.Stage1.BudgetedCuspidalExclusion
