import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeCompactLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeCountSync
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area

/-! The original physical cap process supplies the actual Q.14 prefix law
    on the same WP sample, under the stated persistence window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Classical BigOperators _root_.Topology
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.V5.EndpointWaists
open WP.V5.Stage1.PruningScoreLawTransfer WP.V5.RawFibre WP.V5.EndpointCuts
open WP.V5.Stage1.PruningRetainedStarComparison

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)

include AC in
private theorem actual_source_stable {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : WP.Stable g n := by
  let B := A.model g n X
  let e := chosenSourceLift B.surface
  let : DiscreteTopology e.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul e.group ℍ := chosenSourceLift_free B.surface
  have hPos := WP.V5.Stage1.CollisionCoreEscape.actual_open_projection_area_positive
    e.group univ isOpen_univ Set.univ_nonempty
  rw [Set.image_univ,Set.range_eq_univ.mpr (OrbitSurface.projection_surjective e.group)] at hPos
  have hArea := (sourceIsometry_area B.surface (AC.complete_domain g n X) e).measure_preimage
    (s:=univ) MeasurableSet.univ
  rw [Set.preimage_univ] at hArea
  change OrbitSurface.area e.group univ = B.surface.area univ at hArea
  rw [hArea,B.gauss_bonnet] at hPos
  have hEulerPos : 0 < B.negativeEuler := by
    by_contra! h
    have hz : B.negativeEuler = 0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hPos
  have hEuler := B.euler_eq
  rw [(A.topology g n X).1,(A.topology g n X).2,A.cusped g n X,add_zero] at hEuler
  unfold WP.Stable
  omega

/-- The conditional native score projection and the original Q.14
    score count agree exactly, at every threshold whose physical waist
    radii lie inside the original short-cut length window. -/
theorem native_compact_prefix_eq_pruning_prefix {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (X : G.Moduli g n (fun _ => 0)) (a b : CapPositiveMark) (t : ℝ≥0) (δ : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X (β X) δ)
    (hL : ∀ j ∈ capScoreMarkIndices g n (Ioc (a:ℝ) (b:ℝ)),
      capScoreRadius P g n (j+2) t ≤ δ) :
    (projectCompactNativeScore a b (nativeMarkedCapPoint A AC.complete_domain T β X)).count ℝ≥0
      (nnrealPrefixWindow t) = (originalCapScorePoint H X (Ioc (a:ℝ) (b:ℝ))).count ℝ≥0
        (nnrealPrefixWindow t) := by
  rw [originalCapScorePoint_prefix_count H hg hn]
  apply Nat.cast_injective (R:=ℝ≥0∞)
  rw [← PointMeasure.count_spec]
  change (projectCompactNativeScore a b (nativeMarkedCapPoint A AC.complete_domain T β X)).toMeasure
    (Iic t) = _
  rw [projectCompactNativeScore_mass _ _ _ _ measurableSet_Iic]
  change (nativeMarkedCapPoint A AC.complete_domain T β X).toMeasure
    (Iic t ×ˢ (Subtype.val ⁻¹' Ioc (a:ℝ) (b:ℝ))) = _
  rw [nativeMarkedCapPoint_prefix_mass A AC.complete_domain T β hg hn X t _ measurableSet_Ioc]
  congr 1
  let marks := Ioc (a:ℝ) (b:ℝ)
  change Fintype.card (Σ j : ↥(capScoreMarkIndices g n marks),
    NativePlanarStarCandidates A AC.complete_domain T β (capScoreRadius P g n (j.val+2) t)
      X (fun _ : Fin 1 => j.val+2)) = capScoreCount H X t marks
  rw [Fintype.card_sigma,capScoreCount,← Finset.sum_coe_sort (capScoreMarkIndices g n marks)
    (fun j => H.planarCount X (j+2) (capScoreRadius P g n (j+2) t))]
  apply Finset.sum_congr rfl
  intro j _
  exact native_pruning_singleton_type_count_eq A T AC X β hg (hL j.val j.property) hAgree _

variable (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W) (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include Cuts Slices C MI in
/-- The genuine native marked cap law now supplies the original compact
    prefix law to the dense spectral sandwich. The two finite counts
    are equal on the same WP samples off events of vanishing probability. -/
theorem compact_mark_prefix_laws_from_native_cap_process_of_scale_limits (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hscale : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0))
    (hsub : Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) :
    CompactMarkPrefixPoissonLaws H n := by
  intro a b ha hab
  let a₀ : CapPositiveMark := ⟨a,ha⟩
  let b₀ : CapPositiveMark := ⟨b,ha.trans hab⟩
  let β (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    sourceCuspEquiv W g (n g) (actual_source_stable A T AC X) X
  have hLabels (g : ℕ) (st : WP.Stable g (n g)) :
      SourceLabelsAgree A AC.complete_domain (β g) W st :=
    sourceCuspEquiv_labels W g (n g) st
  obtain ⟨Q,hQ,hNative⟩ := original_native_compact_score_poisson A AC.complete_domain T W Slices C MI
    n hn hsub β hLabels a₀ b₀ hab
  refine ⟨Q,hQ,?_⟩
  intro d s
  let R : ℝ := ∑ i, (s i:ℝ)
  let μ (g : ℕ) := wpProbability G g (n g)
  let Ξ (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    projectCompactNativeScore a₀ b₀ (nativeMarkedCapPoint A AC.complete_domain T (β g) X)
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hMeas : ∀ᶠ g in atTop, AEMeasurable (Ξ g) (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hn₂
    exact ((measurable_projectCompactNativeScore a₀ b₀).comp
      (nativeMarkedCapPoint_measurable A AC.complete_domain T (β g) W Slices MI hg hn₂
        (hLabels g _))).aemeasurable
  have hVec := prefix_vector_law_of_point_law μ Ξ hprob hMeas Q
    (fun t => poisson_pointMeasure_no_atom_at (compactMarkScoreIntensity a b) Q hQ t
      (measure_singleton t)) hNative s
  obtain ⟨Bad,hBad,hprobBad,hAgree⟩ := q_native_short_cap_types_high_probability A T AC Cuts W Slices C MI
    n hn hsub 4 (by norm_num)
  have hBadReal : Tendsto (fun g => (μ g).real (Bad g)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hprobBad
  refine lawConverges_of_eq_off_bad_events (E := Fin d → ℕ) μ
    (fun g X i => (originalCapScorePoint H X (Ioc a b)).count ℝ≥0 (nnrealPrefixWindow (s i)))
    (fun g X i => (Ξ g X).count ℝ≥0 (nnrealPrefixWindow (s i)))
    (Q : Measure (PointMeasure ℝ≥0)) (fun ξ i => ξ.count ℝ≥0 (nnrealPrefixWindow (s i)))
    hprob ?_ ?_ Bad (Eventually.of_forall hBad) ?_ hBadReal hVec
  · filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hn₂
    apply (Measurable.of_eval ?_).aemeasurable
    intro i
    simp_rw [originalCapScorePoint_prefix_count H hg hn₂]
    exact capScoreCount_measurable H g (n g) _ _
  · filter_upwards [hMeas] with g h
    exact (Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (nnrealPrefixWindow (s i)))).comp_aemeasurable h
  · have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (s i).property)
    have hL := capScore_bounded_mark_length_le_of_log_scale P n hn hscale R b hR (ha.le.trans hab.le)
    filter_upwards [hAgree,hL,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hAgree hL hg hn₂
    intro X hX
    have hst : WP.Stable g (n g) := by unfold WP.Stable; omega
    funext i
    symm
    apply native_compact_prefix_eq_pruning_prefix A T AC hg hn₂ (β g) X a₀ b₀ (s i)
      (qPruningLength (n g)) (hAgree hst X hX)
    intro j hj
    let p (i : ℕ) := capMark g (n g) (i+2) ∈ Ioc (a₀:ℝ) (b₀:ℝ)
    letI : DecidablePred p := fun i => Classical.propDecidable (p i)
    change j ∈ (Finset.range (n g - 1)).filter p at hj
    have hj' : j ∈ Finset.range (n g - 1) ∧ p j := Finset.mem_filter.mp hj
    have hm : capMark g (n g) (j+2) ≤ b := hj'.2.2
    have hi : (s i:ℝ) ≤ R :=
      Finset.single_le_sum (fun k _ => (s k).property) (Finset.mem_univ i)
    exact hL (j+2) (by omega) (s i) ⟨(s i).property,hi⟩ _
      ((capScore_le_iff_length_le P hg hn₂ (by omega) (s i) _).mpr le_rfl) hm

include Cuts Slices C MI in
/-- The genuine native marked cap law now supplies the original compact
    prefix law to the dense spectral sandwich. The two finite counts
    are equal on the same WP samples off events of vanishing probability. -/
theorem compact_mark_prefix_laws_from_native_cap_process (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    CompactMarkPrefixPoissonLaws H n :=
  compact_mark_prefix_laws_from_native_cap_process_of_scale_limits A T AC Cuts W Slices C MI n hn
    (persistence_log_div_epsilonS_tendsto_zero P n hn hw) (persistence_subcubic P n hn hw)

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.Geometry.HyperbolicModel.FiniteCut WP.Spectral.RelativeGeodesic

include Cuts Slices C MI in
/-- Equation (18.7) fed by the actual marked cap process of Lemma 18.2.
    The same-source prefix transfer and the original Q.14 sandwich retain
    all positive eigenvalue multiplicities under the 17/2 condition. The Q.5 premise is M.1. -/
theorem source_dense_spectral_poisson_from_m1_and_native_caps_of_sharp_error_scale
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id := by
  let Q := poissonPointProcessLaw quadraticLengthIntensity
  have hQ := poissonPointProcessLaw_isPoisson quadraticLengthIntensity
  let c : ℝ := 1 / (4 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : 2 * Real.pi * c < 1 := by
    change 2 * Real.pi * (1 / (4 * Real.pi)) < 1
    rw [mul_one_div,div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_pos]
  obtain ⟨hscale,hsub⟩ := q14_score_scale_and_subcubic_of_sharp_error_scale P n hn hw
  exact ⟨Q,hQ,source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale
    A T AC Cuts SB W hGraph R C MI RG hm1 n hn hw 1 8 c one_pos le_rfl hc hcδ Q hQ
    (compact_mark_prefix_laws_from_native_cap_process_of_scale_limits A T AC Cuts W Slices C MI n hn hscale hsub)⟩

include Cuts Slices C MI in
/-- Equation (18.7) fed by the actual marked cap process of Lemma 18.2.
    The same-source prefix transfer and the original Q.14 sandwich retain
    all positive eigenvalue multiplicities. The Q.5 premise is M.1. -/
theorem source_dense_spectral_poisson_from_m1_and_native_caps
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id :=
  source_dense_spectral_poisson_from_m1_and_native_caps_of_sharp_error_scale A T AC Cuts W Slices C MI hGraph R RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)

end WP.V5.Stage1.PruningCapScoreComparison
