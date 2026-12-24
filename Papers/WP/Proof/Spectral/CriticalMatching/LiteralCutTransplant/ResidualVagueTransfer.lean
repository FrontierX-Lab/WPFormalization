import Papers.WP.Proof.Probability.PointMeasureCountConvergence
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.ConstantProbability
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Spectral.Hecke.Scalar.MovingEdgeIntensity
import Papers.WP.Proof.Probability.LawConvergenceBadEvent
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents

/-! Vague laws of the actual spectral split follow from exhaustion on each
positive moving tail. A single exceptional event controls all the compact
windows in any given finite vector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory TopologicalSpace WP.Probability WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.CriticalSplit WP.V5.Stage1.SharpCountMatching
open scoped ENNReal _root_.Topology

/-- A relatively compact count is continuous at a point measure with no boundary mass. -/
theorem edgeDeficit_count_continuousAt (B : RelCompactBorelWindow EdgeDeficit)
    (ξ : PointMeasure EdgeDeficit) (hξ : ξ.toMeasure (frontier B.carrier)=0) :
    ContinuousAt (fun ζ : PointMeasure EdgeDeficit=>ζ.count EdgeDeficit B) ξ := by
  obtain ⟨χ,hχ,hOne⟩ := exists_genericVagueCutoff B.compactClosure
  obtain ⟨s,hs⟩ := (B.compactClosure.image (continuous_subtype_val : Continuous (Subtype.val : EdgeDeficit→ℝ))).bddAbove
  let a : EdgeDeficit := ⟨max 1 s + 1,show 0 < max 1 s + 1 by linarith [le_max_left (1:ℝ) s]⟩
  have ha : a∉closure B.carrier := by
    intro h
    have hS : (a:ℝ) ≤ s := hs (mem_image_of_mem Subtype.val h)
    change max (1:ℝ) s + 1 ≤ s at hS
    linarith [le_max_right (1:ℝ) s]
  let ν (ζ : PointMeasure EdgeDeficit) := genericVagueLocalization χ ζ+finiteMeasureAnchor a
  let m (ζ : PointMeasure EdgeDeficit) := (ν ζ).mass
  let N (ζ : PointMeasure EdgeDeficit) := (ν ζ).normalize
  have hC : Continuous (fun ζ=>finiteMeasureCoordinates a (genericVagueLocalization χ ζ)) :=
    (continuous_finiteMeasureCoordinates a).comp (genericVagueLocalization_continuous χ hχ)
  have hMass : Continuous m := continuous_fst.comp hC
  have hNorm : Continuous N := continuous_snd.comp hC
  have hNu (ζ : PointMeasure EdgeDeficit) : ((ν ζ : FiniteMeasure EdgeDeficit) : Measure EdgeDeficit) B.carrier =
      ζ.toMeasure B.carrier := by
    have hA : (finiteMeasureAnchor a : Measure EdgeDeficit) B.carrier=0 := by
      change Measure.dirac a B.carrier = 0
      rw [Measure.dirac_apply' a B.measurableSet]
      exact indicator_of_notMem (fun h=>ha (subset_closure h)) _
    dsimp only [ν]
    rw [FiniteMeasure.toMeasure_add,Measure.add_apply,hA,add_zero,
      genericVagueLocalization_toMeasure,withDensity_apply _ B.measurableSet]
    calc
      _ = ∫⁻ _ in B.carrier, (1:ℝ≥0∞) ∂ζ.toMeasure := by
        apply setLIntegral_congr_fun B.measurableSet
        intro x hx
        change ENNReal.ofReal (χ x) = 1
        rw [hOne (subset_closure hx)]
        simp
      _ = _ := by simp
  have hFront : (N ξ : Measure EdgeDeficit) (frontier B.carrier)=0 := by
    rw [(ν ξ).toMeasure_normalize_eq_of_nonzero (finiteMeasure_add_anchor_ne_zero a _),Measure.smul_apply]
    have hn : (ν ξ : Measure EdgeDeficit) (frontier B.carrier)=0 := by
      rw [FiniteMeasure.toMeasure_add,Measure.add_apply]
      have hLoc := genericVagueLocalization_absolutelyContinuous χ ξ hξ
      have hA : (finiteMeasureAnchor a : Measure EdgeDeficit) (frontier B.carrier)=0 := by
        change Measure.dirac a (frontier B.carrier) = 0
        rw [Measure.dirac_apply' a isClosed_frontier.measurableSet]
        exact indicator_of_notMem (fun h=>ha (frontier_subset_closure h)) _
      rw [hLoc,hA,add_zero]
    rw [hn,smul_zero]
  have hNormB := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hNorm.continuousAt hFront
  have hCoord (ζ : PointMeasure EdgeDeficit) : ζ.toMeasure B.carrier =
      (m ζ:ℝ≥0∞)*(N ζ : Measure EdgeDeficit) B.carrier := by
    rw [←hNu ζ]
    have he := congrArg FiniteMeasure.toMeasure (ν ζ).self_eq_mass_smul_normalize
    exact (congrArg (fun μ : Measure EdgeDeficit=>μ B.carrier) he).trans (Measure.smul_apply _ _ _)
  have hM : Tendsto (fun ζ=>(m ζ:ℝ≥0∞)) (𝓝 ξ) (𝓝 (m ξ:ℝ≥0∞)) :=
    ENNReal.continuous_coe.continuousAt.tendsto.comp hMass.continuousAt
  have hV : ContinuousAt (fun ζ=>ζ.toMeasure B.carrier) ξ := by
    simpa only [ContinuousAt,hCoord] using ENNReal.Tendsto.mul hM
      (Or.inr (measure_ne_top _ _)) hNormB (Or.inr ENNReal.coe_ne_top)
  have hReal : ContinuousAt (fun ζ : PointMeasure EdgeDeficit=>(ζ.count EdgeDeficit B:ℝ)) ξ := by
    simpa only [ContinuousAt,Function.comp_def,PointMeasure.count_spec,ENNReal.toReal_natCast] using
      (ENNReal.tendsto_toReal (window_measure_lt_top EdgeDeficit ξ.toMeasure B).ne).comp hV
  apply (show ContinuousAt (fun _ : PointMeasure EdgeDeficit=>ξ.count EdgeDeficit B) ξ from
    continuousAt_const).congr_of_eventuallyEq
  filter_upwards [hReal.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with ζ hζ
  by_contra hne
  exact (not_lt_of_ge (nat_ne_implies_one_le_abs_sub _ _ hne)) (by simpa only [Metric.mem_ball,Real.dist_eq] using hζ)

private theorem compact_windows_inside_edge_tail {d : ℕ} (B : Fin d→RelCompactBorelWindow EdgeDeficit) :
    ∃ a>0,∀ i,(B i).carrier⊆{x : EdgeDeficit | a≤x.val} := by
  let K := ⋃ i,closure (B i).carrier
  have hK : IsCompact K := isCompact_iUnion (fun i=>(B i).compactClosure)
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1,zero_lt_one,fun i x hx=>?_⟩
    have hIn : x∈K := mem_iUnion.mpr ⟨i,subset_closure hx⟩
    rw [h] at hIn
    exact hIn.elim
  · obtain ⟨s,hs⟩ := (hK.image (continuous_subtype_val : Continuous (Subtype.val : EdgeDeficit→ℝ))).exists_isLeast
      (h.image Subtype.val)
    obtain ⟨u,_,rfl⟩ := hs.1
    refine ⟨u.val,u.property,fun i x hx=>?_⟩
    exact hs.2 ⟨x,mem_iUnion.mpr ⟨i,subset_closure hx⟩,rfl⟩

/-- A same-surface point-process split with vanishing cusp events on every
original positive tail has the asserted joint vague law. -/
theorem moving_edge_joint_residual_cuspidal_law
    {Ω : ℕ→Type u} [∀ g,MeasurableSpace (Ω g)]
    (μ : (g:ℕ)→Measure (Ω g)) (Tot Res Cusp : (g:ℕ)→Ω g→PointMeasure EdgeDeficit)
    (hprob : ∀ᶠ g in atTop,IsProbabilityMeasure (μ g))
    (hT : ∀ g,Measurable (Tot g)) (hR : ∀ g,Measurable (Res g)) (hC : ∀ g,Measurable (Cusp g))
    (hSplit : ∀ g X,(Tot g X).toMeasure=(Res g X).toMeasure+(Cusp g X).toMeasure)
    (hBad : ∀ a>0,Tendsto (fun g=>μ g {X|(Cusp g X).toMeasure {x : EdgeDeficit | a≤x.val}≠0}) atTop (𝓝 0))
    (Q : ProbabilityMeasure (PointMeasure EdgeDeficit)) (hTotal : LawConverges μ Tot Q id) :
    LawConverges μ (fun g X=>(Res g X,Cusp g X)) Q (fun ξ=>(ξ,emptyPointMeasure)) := by
  let : MetrizableSpace (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).1
  let : SecondCountableTopology (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).2
  let : MetricSpace (PointMeasure EdgeDeficit) := TopologicalSpace.metrizableSpaceMetric _
  let Q₀ : ProbabilityMeasure (PointMeasure EdgeDeficit) := ⟨Measure.dirac emptyPointMeasure,inferInstance⟩
  have hWindowMeas {d : ℕ} (B : Fin d→RelCompactBorelWindow EdgeDeficit) :
      Measurable (windowCountVector EdgeDeficit B) :=
    Measurable.of_eval (fun i=>pointMeasure_vague_count_measurable (B i))
  have hEvents {d : ℕ} (B : Fin d→RelCompactBorelWindow EdgeDeficit) :
      ∃ A : (g:ℕ)→Set (Ω g), (∀ g,MeasurableSet (A g)) ∧
        Tendsto (fun g=>(μ g).real (A g)) atTop (𝓝 0) ∧
        ∀ g X,X∉A g→windowCountVector EdgeDeficit B (Res g X)=windowCountVector EdgeDeficit B (Tot g X) ∧
          windowCountVector EdgeDeficit B (Cusp g X)=windowCountVector EdgeDeficit B emptyPointMeasure := by
    obtain ⟨a,ha,hTail⟩ := compact_windows_inside_edge_tail B
    let S : Set EdgeDeficit := {x | a≤x.val}
    let A (g : ℕ) := {X|(Cusp g X).toMeasure S≠0}
    have hMeas : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
    refine ⟨A,fun g=>((measurableSet_singleton (0:ℝ≥0∞)).preimage
      ((pointMeasure_borel_eval_measurable hMeas).comp (hC g))).compl,?_,?_⟩
    · simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hBad a ha)
    · intro g X hX
      have hZ (i : Fin d) : (Cusp g X).toMeasure (B i).carrier=0 :=
        nonpos_iff_eq_zero.mp ((measure_mono (hTail i)).trans (le_of_eq (not_not.mp hX)))
      constructor <;> funext i
      · change (Res g X).count EdgeDeficit (B i)=(Tot g X).count EdgeDeficit (B i)
        apply Nat.cast_injective (R:=ℝ≥0∞)
        rw [←PointMeasure.count_spec,←PointMeasure.count_spec,hSplit,Measure.add_apply,hZ,add_zero]
      · change (Cusp g X).count EdgeDeficit (B i)=emptyPointMeasure.count EdgeDeficit (B i)
        apply Nat.cast_injective (R:=ℝ≥0∞)
        rw [←PointMeasure.count_spec,←PointMeasure.count_spec,hZ]
        rfl
  have hResLaw : LawConverges μ Res Q id := by
    apply pointMeasure_vague_of_count_vectors_proved EdgeDeficit μ Res hprob
      (Eventually.of_forall fun g=>(hR g).aemeasurable) Q
    intro d B hNull
    have hCT : LawConverges μ (fun g X=>windowCountVector EdgeDeficit B (Tot g X)) Q
        (windowCountVector EdgeDeficit B) := by
      apply lawConverges_comp_of_eventually_ae_continuous μ Tot Q id (windowCountVector EdgeDeficit B)
        hprob (Eventually.of_forall fun g=>(hT g).aemeasurable) aemeasurable_id (hWindowMeas B) ?_ hTotal
      filter_upwards [Filter.eventually_all.mpr hNull] with ξ hξ
      exact continuousAt_pi.mpr (fun i=>edgeDeficit_count_continuousAt (B i) ξ (hξ i))
    obtain ⟨A,hA,hBadA,hE⟩ := hEvents B
    exact lawConverges_of_eq_off_bad_events μ (fun g X=>windowCountVector EdgeDeficit B (Res g X))
      (fun g X=>windowCountVector EdgeDeficit B (Tot g X)) Q (windowCountVector EdgeDeficit B) hprob
      (Eventually.of_forall fun g=>((hWindowMeas B).comp (hR g)).aemeasurable)
      (Eventually.of_forall fun g=>((hWindowMeas B).comp (hT g)).aemeasurable)
      A (Eventually.of_forall hA) (Eventually.of_forall fun g X hX=>(hE g X hX).1) hBadA hCT
  have hCuspLaw : LawConverges μ Cusp Q₀ id := by
    apply pointMeasure_vague_of_count_vectors_proved EdgeDeficit μ Cusp hprob
      (Eventually.of_forall fun g=>(hC g).aemeasurable) Q₀
    intro d B _
    obtain ⟨A,hA,hBadA,hE⟩ := hEvents B
    apply lawConverges_of_eq_off_bad_events μ (fun g X=>windowCountVector EdgeDeficit B (Cusp g X))
      (fun _ _=>windowCountVector EdgeDeficit B emptyPointMeasure) Q₀ (windowCountVector EdgeDeficit B) hprob
      (Eventually.of_forall fun g=>((hWindowMeas B).comp (hC g)).aemeasurable)
      (Eventually.of_forall fun _=>aemeasurable_const) A (Eventually.of_forall hA)
      (Eventually.of_forall fun g X hX=>(hE g X hX).2) hBadA
    intro f
    have he : (∫ ξ : PointMeasure EdgeDeficit,f (windowCountVector EdgeDeficit B ξ) ∂(Q₀:Measure _)) =
        f (windowCountVector EdgeDeficit B emptyPointMeasure) := by
      exact integral_dirac _ _
    rw [he]
    apply tendsto_const_nhds.congr'
    filter_upwards [hprob] with g hg
    let _ := hg
    simp
  exact lawConverges_prodMk_const_eventually μ Res Cusp Q id emptyPointMeasure hprob
    (Eventually.of_forall fun g=>(hR g).aemeasurable) (Eventually.of_forall fun g=>(hC g).aemeasurable)
    aemeasurable_id hResLaw
    (law_to_dirac_distance_probability μ Cusp emptyPointMeasure hprob hC hCuspLaw)

end WP.V5.Stage1.LiteralCutTransplant
