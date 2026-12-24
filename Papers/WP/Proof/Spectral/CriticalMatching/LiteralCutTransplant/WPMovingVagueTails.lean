import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueSource
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualVagueTransfer
import Papers.WP.Proof.Probability.LawConvergenceTruncation
import Papers.WP.Proof.Probability.MarkedPoissonPrefix

/-! Recover the joint closed upper-tail counts from the actual vague limit
and the first moments in Theorem 16.1. The tail cutoff uses the same Poisson
measure at every threshold, retaining the dependence of overlapping tails. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set Filter MeasureTheory TopologicalSpace WP.Probability WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open scoped ENNReal Topology

namespace WP.V5.Stage1.LiteralCutTransplant

private def closedTail (a : ℝ) : Set EdgeDeficit := {x | a≤x.val}

private theorem closedTail_measurable (a : ℝ) : MeasurableSet (closedTail a) :=
  measurableSet_le measurable_const measurable_subtype_coe

private theorem tail_hit_le_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → PointMeasure EdgeDeficit) (hX : Measurable X) (a : ℝ) :
    μ {ω | (X ω).toMeasure (closedTail a) ≠ 0} ≤ ∫⁻ ω,(X ω).toMeasure (closedTail a) ∂μ := by
  have hEval := (pointMeasure_borel_eval_measurable (closedTail_measurable a)).comp hX
  have he : {ω | (X ω).toMeasure (closedTail a) ≠ 0} = {ω | 1 ≤ (X ω).toMeasure (closedTail a)} := by
    ext ω
    constructor
    · intro h
      obtain ⟨x,hx,hAtom⟩ := pointMeasure_exists_atom_of_measure_ne_zero (X ω) h
      exact (pointMeasure_one_le_singleton (X ω) hAtom).trans (measure_mono (singleton_subset_iff.mpr hx))
    · exact fun h h0 => (show ¬ (1:ℝ≥0∞) ≤ 0 by simp) (h0 ▸ h)
  rw [he]
  simpa only [one_mul, Function.comp_apply] using mul_meas_ge_le_lintegral (μ := μ) hEval 1

private theorem closed_tail_eq_bin_count (ξ : PointMeasure EdgeDeficit)
    (a b : ℝ) (ha : 0<a) (h : ξ.toMeasure (closedTail b) = 0) :
    ξ.toMeasure (closedTail a) = (ξ.count EdgeDeficit (movingDeficitWindow a b ha) : ℝ≥0∞) := by
  have he : (movingDeficitWindow a b ha).carrier = closedTail a \ closedTail b := by
    ext x
    simp only [movingDeficitWindow,closedTail,mem_ofPred_eq,Set.mem_sdiff,not_le]
  rw [←PointMeasure.count_spec,he,measure_sdiff_null h]

/-- All finite vectors of the actual closed upper-tail counts have the
joint distribution of evaluations of the same limiting edge PPP. The
first moments control the passage from bounded bins to their unbounded tails. -/
theorem moving_edge_joint_closed_tail_counts {Ω : ℕ → Type u} [∀ g, MeasurableSpace (Ω g)]
    (μ : (g : ℕ) → Measure (Ω g)) (X : (g : ℕ) → Ω g → PointMeasure EdgeDeficit)
    (hP : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) (hX : ∀ g, Measurable (X g))
    (hVague : LawConverges μ X movingEdgePoissonLaw id)
    (hMeans : ∀ a : ℝ,0<a → Tendsto (fun g => ∫⁻ ω,(X g ω).toMeasure (closedTail a) ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0<a i) :
    LawConverges μ (fun g ω i => (X g ω).toMeasure (closedTail (a i)))
      movingEdgePoissonLaw (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure (closedTail (a i))) := by
  let : MetrizableSpace (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).1
  let : SecondCountableTopology (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).2
  let Q : Measure (PointMeasure EdgeDeficit) := movingEdgePoissonLaw
  let r (K : ℕ) : ℝ := ((K+1 : ℕ) : ℝ)
  have hr (K : ℕ) : 0<r K := by dsimp [r]; positivity
  let N (ξ : PointMeasure EdgeDeficit) (i : Fin d) := ξ.toMeasure (closedTail (a i))
  let bins (K : ℕ) (i : Fin d) := movingDeficitWindow (a i) (r K) (ha i)
  let C (K : ℕ) (ξ : PointMeasure EdgeDeficit) (i : Fin d) : ℝ≥0∞ := ξ.count EdgeDeficit (bins K i)
  let F (K : ℕ) := {ξ : PointMeasure EdgeDeficit | ξ.toMeasure (closedTail (r K)) ≠ 0}
  have hF (K : ℕ) : MeasurableSet (F K) :=
    ((pointMeasure_borel_eval_measurable (closedTail_measurable (r K)))
      (measurableSet_singleton 0)).compl
  have hN : Measurable N := Measurable.of_eval fun i =>
    pointMeasure_borel_eval_measurable (closedTail_measurable (a i))
  have hC (K : ℕ) : Measurable (C K) := Measurable.of_eval fun i =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (pointMeasure_vague_count_measurable (bins K i))
  have hEq (K : ℕ) (ξ : PointMeasure EdgeDeficit) (hξ : ξ∉F K) : N ξ=C K ξ := by
    funext i
    exact closed_tail_eq_bin_count ξ (a i) (r K) (ha i) (not_not.mp hξ)
  have hRate : Tendsto (fun K => ENNReal.ofReal (edgeIntensityConstant/r K)) atTop (𝓝 0) := by
    have hR : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hInv : Tendsto (fun K => (r K)⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp hR
    have h : Tendsto (fun K => edgeIntensityConstant/r K) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero,div_eq_mul_inv] using hInv.const_mul edgeIntensityConstant
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hQLaw (K : ℕ) : LawConverges μ (fun g ω => C K (X g ω)) Q (C K) := by
    have hNull (i : Fin d) : ∀ᵐ ξ ∂Q, ξ.toMeasure (frontier (bins K i).carrier)=0 := by
      have hB : MeasurableSet (frontier (bins K i).carrier) := isClosed_frontier.measurableSet
      apply (lintegral_eq_zero_iff (pointMeasure_borel_eval_measurable hB)).mp
      rw [poisson_pointMeasure_lintegral_eval EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw
        movingEdgePoissonLaw_isPoisson _ hB]
      exact movingDeficitWindow_frontier_null (a i) (r K) (ha i)
    apply lawConverges_comp_of_eventually_ae_continuous μ X Q id (C K) hP
      (Eventually.of_forall fun g => (hX g).aemeasurable) aemeasurable_id (hC K) ?_ hVague
    filter_upwards [Filter.eventually_all.mpr hNull] with ξ hξ
    exact continuousAt_pi.mpr (fun i =>
      (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ≥0∞))).continuousAt.comp
        (edgeDeficit_count_continuousAt (bins K i) ξ (hξ i)))
  have hLimit : LawConverges (fun _ : ℕ => Q) (fun K => C K) Q N := by
    have hSmall : Tendsto (fun K => Q.real (F K)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => measureReal_nonneg) ?_ ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hRate)
      intro K
      have h := tail_hit_le_mean Q id measurable_id (r K)
      change Q (F K) ≤ ∫⁻ ξ : PointMeasure EdgeDeficit,ξ.toMeasure (closedTail (r K)) ∂(movingEdgePoissonLaw : Measure _) at h
      rw [poisson_pointMeasure_lintegral_eval EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw
        movingEdgePoissonLaw_isPoisson _ (closedTail_measurable (r K)),closedTail,movingEdgeIntensity_upper_tail _ (hr K)] at h
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    apply lawConverges_of_eq_off_bad_events (fun _ : ℕ => Q) C (fun _ : ℕ => N) Q N
      (Eventually.of_forall fun _ => hQ) (Eventually.of_forall fun K => (hC K).aemeasurable)
      (Eventually.of_forall fun _ => hN.aemeasurable) F (Eventually.of_forall hF)
      (Eventually.of_forall fun K ξ hξ => (hEq K ξ hξ).symm) hSmall
    exact fun f => tendsto_const_nhds
  let Bad (K g : ℕ) := X g ⁻¹' F K
  apply lawConverges_of_truncations μ (fun g ω => N (X g ω)) (fun K g ω => C K (X g ω))
    (fun _ => Q) C Q N hP (Eventually.of_forall fun g => (hN.comp (hX g)).aemeasurable)
    (fun K => Eventually.of_forall fun g => ((hC K).comp (hX g)).aemeasurable) Bad
    (fun K => Eventually.of_forall fun g => (hF K).preimage (hX g))
    (fun K => Eventually.of_forall fun g ω hω => hEq K (X g ω) hω) ?_ hQLaw hLimit
  intro ε hε
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp (hRate.eventually
    (gt_mem_nhds (show 0<ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr (by positivity))))
  refine ⟨K0,fun K hK => ?_⟩
  have hSmall : ENNReal.ofReal (edgeIntensityConstant/r K) < ENNReal.ofReal ε :=
    (hK0 K hK).trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith))
  filter_upwards [(hMeans (r K) (hr K)).eventually_le_const hSmall] with g hg
  have hHit := tail_hit_le_mean (μ g) (X g) (hX g) (r K)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hHit.trans hg)
  change ((μ g) {ω | (X g ω).toMeasure (closedTail (r K)) ≠ 0}).toReal ≤ ε
  simpa only [ENNReal.toReal_ofReal hε.le] using h

/-- The joint upper-tail clause of Theorem 16.1 follows on the same actual
WP spectrum from the vague law and its first moments proved in
`wp_moving_actual_vague_and_tail_means_of_original_geometry`. -/
theorem wp_actual_moving_edge_joint_closed_tail_counts
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (h : LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
      ∀ a : ℝ, 0<a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0<a i) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a i≤x.val})
      movingEdgePoissonLaw (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i≤x.val}) := by
  have hp : ∀ᶠ g in atTop, IsProbabilityMeasure (wpProbability G g (n g)) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  exact moving_edge_joint_closed_tail_counts _ _ hp
    (fun g => movingSourceDeficitPoint_measurable hG Q g (n g)) h.1 h.2 d a ha

end WP.V5.Stage1.LiteralCutTransplant
