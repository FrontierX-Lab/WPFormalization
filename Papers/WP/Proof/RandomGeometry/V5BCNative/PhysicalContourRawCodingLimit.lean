import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRawLabelSpace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProxyFromWeakCodingLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCodingScale

/-! The uniform height and raw edge-label part of Budd–Curien Theorem
24, (43). The continuous interpolation error and its limiting value
are consequences of the original uniform path theorem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped Topology unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling WholePrefixCoupling RawOrdinaryContour

abbrev OriginalRawCodingObservation := C(I,ℝ) × LabelSpace

/-- The original joint observation reads the exact height and the
uninterpolated edge-label process from one strict finite tree. -/
def actualRawCodingObservation (n : ℕ) (t : StrictFiniteTree 0) : OriginalRawCodingObservation :=
  (finiteNormalizedContourHeight t.val,actualScaledLabels n t)

theorem measurable_actualRawCodingObservation (n : ℕ) :
    let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
    Measurable (actualRawCodingObservation n) := by
  intro
  exact (measurable_finiteNormalizedContourHeight.comp measurable_subtype_coe).prodMk
    (measurable_actualScaledLabels n)

def originalRawCodingLimit {K : Type} (H Z : K → C(ℝ,ℝ)) (w : K) :
    OriginalRawCodingObservation :=
  ((H w).comp contourIntervalInclusion,ofContinuous ((Z w).comp contourIntervalInclusion))

theorem measurable_originalRawCodingLimit {K : Type} [MeasurableSpace K]
    [MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (H Z : K → C(ℝ,ℝ)) (hH : Measurable H) (hZ : Measurable Z) :
    let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
    Measurable (originalRawCodingLimit H Z) := by
  intro
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  have hr : Measurable (fun g : C(ℝ,ℝ) => g.comp contourIntervalInclusion) :=
    (ContinuousMap.continuous_precomp contourIntervalInclusion).measurable
  exact (hr.comp hH).prodMk (continuous_ofContinuous.measurable.comp (hr.comp hZ))

/-- Weak convergence of the original raw paths implies the
interpolated observation law needed for (68), with a vanishing error
coordinate. This transfer uses the uniform metric of BC Theorem 24,
including the finite label values at turning times. -/
theorem actual_coding_weak_of_original_raw_weak
    {K : Type} [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K]
    [MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (S : ProbabilityMeasure K)
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (hPos : ∀ n, 0 < size n)
    (H Z : K → C(ℝ,ℝ)) (hH : Measurable H) (hZ : Measurable Z) :
    let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
    Tendsto (fun n => (strictFiniteBCTreeProbability (size n) (hPos n)).map
      (actualRawCodingObservation (size n))) atTop (𝓝 (S.map (originalRawCodingLimit H Z))) →
    Tendsto (fun n => (strictFiniteBCTreeProbability (size n) (hPos n)).map
      (actualOrdinaryContourCodingObservation (size n))) atTop (𝓝 (S.map (ordinaryContourCodingLimit H Z))) := by
  intro mI hWeak
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  let : StandardBorelSpace (StrictFiniteTree 0) :=
    (SourceConstruction.measurableSet_finiteStrict 0).standardBorel
  let μ (n : ℕ) := strictFiniteBCTreeProbability (size n) (hPos n)
  let : Nonempty (StrictFiniteTree 0) := nonempty_of_isProbabilityMeasure (μ 0).toMeasure
  let raw (n : ℕ) := actualRawCodingObservation (size n)
  let L := originalRawCodingLimit H Z
  have hL := measurable_originalRawCodingLimit H Z hH hZ
  obtain ⟨P,hP,hTrees,hConv⟩ := exists_raw_coupling_of_observation_tendsto μ raw
    (fun n => measurable_actualRawCodingObservation (size n)) (S.map L) hWeak
  let E := OriginalRawCodingObservation
  let W := ((ℕ→E)×E)×(ℕ→StrictFiniteTree 0)
  let lim (w : W) := w.1.2
  have hLim : Measurable lim := measurable_snd.comp measurable_fst
  obtain ⟨Q,hQ,hS,hGraph⟩ := exists_observed_limit_augmentation P S L lim hL hLim hP
  let t (n : ℕ) (w : W×K) := w.1.2 n
  have ht (n : ℕ) : Measurable (t n) := (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
  have hLaw (n : ℕ) : Q.toMeasure.map (t n) = (μ n).toMeasure := by
    have hRead : Measurable (fun w : W => w.2 n) := (measurable_pi_apply n).comp measurable_snd
    change Q.toMeasure.map ((fun w : W => w.2 n) ∘ Prod.fst) = _
    rw [←Measure.map_map hRead measurable_fst,hQ,hTrees n]
  have hN : ∀ᵐ w ∂Q.toMeasure, ∀ n, (t n w).val.1.numLeaves = size n := by
    apply ae_all_iff.mpr
    intro n
    have h := strict_bc_tree_ae_actual_size (size n) (hPos n)
    change ∀ᵐ u ∂(μ n).toMeasure, u.val.1.numLeaves = size n at h
    rw [←hLaw n] at h
    exact ae_of_ae_map (ht n).aemeasurable h
  have hJoint : ∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => raw n (t n w)) atTop (𝓝 (L w.2)) := by
    have h := ae_of_ae_map (μ:=Q.toMeasure)
      (p:=fun w => Tendsto (fun n => raw n (w.2 n)) atTop (𝓝 w.1.2))
      measurable_fst.aemeasurable (by rw [hQ]; exact hConv)
    filter_upwards [h,hGraph] with w hw hw'
    rwa [hw']
  let V (n : ℕ) (w : W×K) := actualOrdinaryContourCodingObservation (size n) (t n w)
  let code (w : W×K) := ordinaryContourCodingLimit H Z w.2
  have hV (n : ℕ) : Measurable (V n) :=
    (measurable_actualOrdinaryContourCodingObservation (size n)).comp (ht n)
  have hCode : Measurable (ordinaryContourCodingLimit H Z) :=
    measurable_ordinaryContourCodingLimit H Z hH hZ
  have hCod : Measurable code := hCode.comp measurable_snd
  have hA : ∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => V n w) atTop (𝓝 (code w)) := by
    filter_upwards [hN,hJoint] with w hw hRaw
    have hHeight : Tendsto (fun n => finiteNormalizedContourHeight (t n w).val) atTop
        (𝓝 ((H w.2).comp contourIntervalInclusion)) := continuous_fst.continuousAt.tendsto.comp hRaw
    have hScaled : Tendsto (fun n => actualScaledLabels (size n) (t n w)) atTop
        (𝓝 (ofContinuous ((Z w.2).comp contourIntervalInclusion))) := continuous_snd.continuousAt.tendsto.comp hRaw
    apply actual_ordinary_coding_observations_tendsto size hSize (fun n => t n w) hw _ _ hHeight
    intro ε hε
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hScaled (ε/2) (half_pos hε))] with n hn
    intro s
    have hFixed := (label_dist_le_iff _ _ (ε/2) (by positivity)).mp hn.le
    have h := actual_open_visit_label_error_le (size n) (t n w)
      ((Z w.2).comp contourIntervalInclusion) (ε/2) hFixed s
    exact h.trans_lt (half_lt_self hε)
  have hOut := tendsto_probability_map_of_ae Q V code hV hCod hA
  have hLawV (n : ℕ) : Q.map (V n) = (μ n).map (actualOrdinaryContourCodingObservation (size n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.toMeasure.map (actualOrdinaryContourCodingObservation (size n) ∘ t n) = _
    rw [←Measure.map_map (measurable_actualOrdinaryContourCodingObservation (size n)) (ht n),hLaw n]
    rfl
  have hLawCode : Q.map code = S.map (ordinaryContourCodingLimit H Z) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.toMeasure.map (ordinaryContourCodingLimit H Z ∘ Prod.snd) = _
    rw [←Measure.map_map hCode measurable_snd,hS]
    rfl
  simpa only [hLawV,hLawCode] using hOut

/-- With the original (N+1) leaves and both printed constants, the
height/label projection of BC (43) supplies the observation limit.
The input retains the raw fixed-vertex edge labels. -/
theorem actual_bc24_observation_weak_of_raw
    [MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (S : ProbabilityMeasure (C(ℝ,ℝ)×C(ℝ,ℝ))) :
    let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
    let H (w : C(ℝ,ℝ)×C(ℝ,ℝ)) := originalBCContourHeightScale • w.1
    let Z (w : C(ℝ,ℝ)×C(ℝ,ℝ)) := (2*WP.V5.Brownian.cWP) • w.2
    Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
      (actualRawCodingObservation (n+1))) atTop (𝓝 (S.map (originalRawCodingLimit H Z))) →
    Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n+1) (Nat.succ_pos n)).map
      (actualOrdinaryContourCodingObservation (n+1))) atTop (𝓝 (S.map (ordinaryContourCodingLimit H Z))) := by
  intro mI H Z hWeak
  exact actual_coding_weak_of_original_raw_weak S (fun n => n+1)
    (tendsto_add_atTop_nat 1) Nat.succ_pos H Z
    ((continuous_const_smul _).measurable.comp measurable_fst)
    ((continuous_const_smul _).measurable.comp measurable_snd) hWeak

end WP.V5.Brownian.BC
