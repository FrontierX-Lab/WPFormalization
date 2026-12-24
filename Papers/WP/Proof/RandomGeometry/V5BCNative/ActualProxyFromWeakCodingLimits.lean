import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProxyFromCodingLimits

/-! The BC Theorem 24 observation limit yields a uniform path coupling
on the original strict tree laws. The observation records only height,
labels and their vanishing approximation error. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped Topology unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling WholePrefixCoupling

/-- Actual conditioned tree probability with its original measurable carrier. -/
def strictFiniteBCTreeProbability (n : ℕ) (hn : 0 < n) : ProbabilityMeasure (StrictFiniteTree 0) :=
  ⟨strictFiniteBCTreeLaw n,actual_strict_finite_probability n hn⟩

/-- The observed coding limit retains only the two original paths
restricted to contour time and the zero interpolation error. -/
def ordinaryContourCodingLimit {K : Type} (H Z : K → C(ℝ,ℝ)) (w : K) :
    OrdinaryContourCodingObservation :=
  ((H w).comp contourIntervalInclusion,(Z w).comp contourIntervalInclusion,0)

theorem measurable_ordinaryContourCodingLimit {K : Type} [MeasurableSpace K]
    [MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (H Z : K → C(ℝ,ℝ)) (hH : Measurable H) (hZ : Measurable Z) :
    let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
    Measurable (ordinaryContourCodingLimit H Z) := by
  intro
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  exact ((ContinuousMap.continuous_precomp contourIntervalInclusion).measurable.comp hH).prodMk
    (((ContinuousMap.continuous_precomp contourIntervalInclusion).measurable.comp hZ).prodMk measurable_const)

/-- Realize the observation form of BC Theorem 24 on the true strict
finite trees. The raw labels, including turn values, converge uniformly
on that same realization. The full coding limit has its prescribed law. -/
theorem exists_actual_ordinary_uniform_coding_limits_of_observed_weak
    {K : Type} [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K]
    [MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (S : ProbabilityMeasure K)
    (size : ℕ → ℕ) (hPos : ∀ n, 0 < size n)
    (H Z : K → C(ℝ,ℝ)) (hH : Measurable H) (hZ : Measurable Z)
    (hWeak : let _ : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
      Tendsto (fun n => (strictFiniteBCTreeProbability (size n) (hPos n)).map
        (actualOrdinaryContourCodingObservation (size n))) atTop (𝓝 (S.map (ordinaryContourCodingLimit H Z)))) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      let _ := mΩ
      ∃ (Q : ProbabilityMeasure Ω) (tree : ℕ → Ω → StrictFiniteTree 0) (code : Ω → K),
        (∀ n, Measurable (tree n)) ∧ Measurable code ∧
        (∀ n, Q.toMeasure.map (tree n) = strictFiniteBCTreeLaw (size n)) ∧
        Q.toMeasure.map code = S.toMeasure ∧
        (∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
          atTop (𝓝 ((H (code w)).comp contourIntervalInclusion))) ∧
        (∀ᵐ w ∂Q.toMeasure, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
          |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z (code w) s| < ε) := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  let : StandardBorelSpace (StrictFiniteTree 0) :=
    (SourceConstruction.measurableSet_finiteStrict 0).standardBorel
  let μ (n : ℕ) := strictFiniteBCTreeProbability (size n) (hPos n)
  let : Nonempty (StrictFiniteTree 0) := nonempty_of_isProbabilityMeasure (μ 0).toMeasure
  let f (n : ℕ) := actualOrdinaryContourCodingObservation (size n)
  let g := ordinaryContourCodingLimit H Z
  have hg := measurable_ordinaryContourCodingLimit H Z hH hZ
  obtain ⟨P,hP,hTreeLaw,hConv⟩ := exists_raw_coupling_of_observation_tendsto μ f
    (fun n => measurable_actualOrdinaryContourCodingObservation (size n)) (S.map g) hWeak
  let E := OrdinaryContourCodingObservation
  let W := ((ℕ→E)×E)×(ℕ→StrictFiniteTree 0)
  let v (w : W) := w.1.2
  have hv : Measurable v := measurable_snd.comp measurable_fst
  obtain ⟨Q,hQ,hS,hGraph⟩ := exists_observed_limit_augmentation P S g v hg hv hP
  let tree (n : ℕ) (w : W×K) := w.1.2 n
  have hTree (n : ℕ) : Measurable (tree n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
  have hLaw (n : ℕ) : Q.toMeasure.map (tree n) = strictFiniteBCTreeLaw (size n) := by
    change Q.toMeasure.map ((fun w => w.2 n) ∘ Prod.fst) = _
    have he : Measurable (fun w : W => w.2 n) := (measurable_pi_apply n).comp measurable_snd
    rw [←Measure.map_map he measurable_fst,hQ,hTreeLaw n]
    rfl
  have hLimit : ∀ᵐ w ∂Q.toMeasure,
      Tendsto (fun n => f n (tree n w)) atTop (𝓝 (g w.2)) := by
    have h := ae_of_ae_map (μ:=Q.toMeasure)
      (p:=fun w => Tendsto (fun n => f n (w.2 n)) atTop (𝓝 w.1.2))
      measurable_fst.aemeasurable (by rw [hQ]; exact hConv)
    filter_upwards [h,hGraph] with w hw hw'
    rwa [hw']
  refine ⟨W×K,_,Q,tree,Prod.snd,hTree,measurable_snd,hLaw,hS,?_,?_⟩
  · filter_upwards [hLimit] with w hw
    exact continuous_fst.continuousAt.tendsto.comp hw
  · filter_upwards [hLimit] with w hw
    exact actual_ordinary_label_uniform_of_coding_observations _ _ _ _ hw

end WP.V5.Brownian.BC
