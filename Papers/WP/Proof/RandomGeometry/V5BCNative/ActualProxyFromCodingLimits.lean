import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCodingObservation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyVertexAlmostSure
import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.ObservedLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixCoupling.Carrier

/-! Extract BC (68) from its height/label source alone. The metric limit
is selected by the actual finite WP geometry on that joint source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped Topology unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling WP.V5.Brownian.BC.Geometry WholePrefixCoupling

theorem actual_strict_finite_probability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (strictFiniteBCTreeLaw n) := by
  have : IsProbabilityMeasure (fixedSizeTreeMeasure 0 n) := CriticalNormalization.actual_fixedSizeTreeMeasure_probability 0
    ⟨le_rfl,Real.pi_pos⟩ n hn
  apply isProbabilityMeasure_iff.mpr
  have h := congrArg (fun μ : Measure FiniteTree => μ univ)
    (strictFiniteBCTreeLaw_map_val n hn)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at h
  exact h.trans measure_univ

private theorem actual_size_ae {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (tree : ℕ → Ω → StrictFiniteTree 0) (ht : ∀ n, Measurable (tree n))
    (hT : ∀ n, Q.map (tree n) = strictFiniteBCTreeLaw (N n)) :
    ∀ᵐ w ∂Q, ∀ n, (tree n w).val.1.numLeaves = N n := by
  apply ae_all_iff.mpr
  intro n
  have h := strict_bc_tree_ae_actual_size (N n) (hN n)
  rw [←hT n] at h
  exact ae_of_ae_map (ht n).aemeasurable h

private theorem ae_coding_range_compact {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [MetricSpace E] (Q : Measure Ω) (Y : ℕ → Ω → E) (y : Ω → E)
    (h : ∀ᵐ w ∂Q, Tendsto (fun n => Y n w) atTop (𝓝 (y w))) :
    ∀ᵐ w ∂Q, IsCompact (closure (range (fun n => Y n w))) := by
  filter_upwards [h] with w hw
  apply hw.isCompact_insert_range.of_isClosed_subset isClosed_closure
  exact closure_minimal (subset_insert _ _) hw.isCompact_insert_range.isClosed

/-- Given only a realization of the original height/label uniform
limit of BC Theorem 24, choose a further subsequence with the actual
physical finite joint convergence (68). The limit retains the full
original coding law; the physical distance is an output. -/
theorem exists_actual_ordinary_proxy_joint_limits
    (F : ClassicalFiniteGeometrySource)
    {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K]
    [mFull : MeasurableSpace C(ℝ,ℝ)] [BorelSpace C(ℝ,ℝ)]
    (Q : ProbabilityMeasure Ω) (S : ProbabilityMeasure K)
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (hPos : ∀ n, 0 < size n)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, Q.toMeasure.map (tree n) = strictFiniteBCTreeLaw (size n))
    (code : Ω → K) (hCode : Measurable code) (hCodeLaw : Q.toMeasure.map code = S.toMeasure)
    (H Z : K → C(ℝ,ℝ)) (hH : Measurable H) (hZ : Measurable Z)
    (hHeight : ∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
      atTop (𝓝 ((H (code w)).comp contourIntervalInclusion)))
    (hLabels : ∀ᵐ w ∂Q.toMeasure, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z (code w) s| < ε) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω'),
      let _ := mΩ'
      ∃ (Q' : Measure Ω') (_ : IsProbabilityMeasure Q')
        (tree' : ℕ → Ω' → StrictFiniteTree 0) (code' : Ω' → K) (D : Ω' → C(I×I,ℝ)),
        (∀ n, Measurable (tree' n)) ∧ Measurable code' ∧
        (∀ n, Q'.map (tree' n) = strictFiniteBCTreeLaw (size (k n))) ∧ Q'.map code' = S.toMeasure ∧
        Measurable (fun p : Ω' × (I×I) => D p.1 p.2) ∧
        (∀ᵐ w ∂Q', Tendsto (fun n => finiteNormalizedContourHeight (tree' n w).val)
          atTop (𝓝 ((H (code' w)).comp contourIntervalInclusion))) ∧
        (∀ᵐ w ∂Q', ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
          |((size (k n):ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree' n w) s-Z (code' w) s| < ε) ∧
        (∀ᵐ w ∂Q', ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
          |((size (k n):ℝ)+1)^(-(1/4:ℝ))*actualFiniteContourProxyDistance F (size (k n)) (tree' n w) s t -
            D w (s,t)| < ε) := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let : BorelSpace C(I×I,ℝ) := ⟨rfl⟩
  let : StandardBorelSpace (StrictFiniteTree 0) :=
    (SourceConstruction.measurableSet_finiteStrict 0).standardBorel
  have : IsProbabilityMeasure (strictFiniteBCTreeLaw (size 0)) :=
    actual_strict_finite_probability _ (hPos 0)
  let : Nonempty (StrictFiniteTree 0) := nonempty_of_isProbabilityMeasure
    (strictFiniteBCTreeLaw (size 0))
  have hN := actual_size_ae Q.toMeasure size hPos tree hTree hLaw
  let f (w : K) : OrdinaryContourCodingObservation :=
    ((H w).comp contourIntervalInclusion,(Z w).comp contourIntervalInclusion,0)
  have hf : Measurable f :=
    ((ContinuousMap.continuous_precomp contourIntervalInclusion).measurable.comp hH).prodMk
    (((ContinuousMap.continuous_precomp contourIntervalInclusion).measurable.comp hZ).prodMk measurable_const)
  have hV : ∀ᵐ w ∂Q.toMeasure,
      Tendsto (fun n => actualOrdinaryContourCodingObservation (size n) (tree n w)) atTop (𝓝 (f (code w))) := by
    filter_upwards [hN,hHeight,hLabels] with w hw hh hl
    exact actual_ordinary_coding_observations_tendsto size hSize (fun n => tree n w) hw
      (H (code w)) (Z (code w)) hh hl
  obtain ⟨good,hGood,hAG⟩ := exists_subseq_ae_original_finite_contour_path_good Q.toMeasure size
    hSize tree hTree (fun n _ => hLaw n)
  let n₀ := size ∘ good
  let t₀ := tree ∘ good
  let y (n : ℕ) (w : Ω) := actualOrdinaryContourCodingObservation (n₀ n) (t₀ n w)
  let d (n : ℕ) (t : StrictFiniteTree 0) := continuousActualOrdinaryProxyDistance F (n₀ n) t
  have hSize₀ := hSize.comp hGood.tendsto_atTop
  have hy (n : ℕ) : Measurable (y n) := (measurable_actualOrdinaryContourCodingObservation _).comp (hTree _)
  have hd (n : ℕ) : Measurable (d n) := measurable_continuousActualOrdinaryProxyDistance F _
  have hVa : ∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => y n w) atTop (𝓝 (f (code w))) := by
    filter_upwards [hV] with w hw
    exact hw.comp hGood.tendsto_atTop
  have hVt := all_marginals_tight_of_ae_compact_range Q.toMeasure y hy
    (ae_coding_range_compact Q.toMeasure y (f ∘ code) hVa)
  have hT := actual_ordinary_joint_proxy_laws_tight F Q.toMeasure n₀ hSize₀ t₀
    (fun n => hTree (good n)) y hy hVt (Z ∘ code) (by
      filter_upwards [hN,hLabels,hAG] with w hN hL hG
      exact ⟨fun n => hN (good n),hG,fun ε hε => hGood.tendsto_atTop.eventually (hL ε hε)⟩)
  let μ (n : ℕ) : ProbabilityMeasure (StrictFiniteTree 0) :=
    ⟨strictFiniteBCTreeLaw (n₀ n),actual_strict_finite_probability _ (hPos _)⟩
  let o (n : ℕ) (t : StrictFiniteTree 0) :=
    (actualOrdinaryContourCodingObservation (n₀ n) t,d n t)
  have ho (n : ℕ) : Measurable (o n) := (measurable_actualOrdinaryContourCodingObservation _).prodMk (hd n)
  have hObsLaw (n : ℕ) :
      (μ n).toMeasure.map (o n) = Q.toMeasure.map (fun w => (y n w,d n (t₀ n w))) := by
    change (strictFiniteBCTreeLaw (size (good n))).map (o n) = Q.toMeasure.map (o n ∘ t₀ n)
    rw [←hLaw (good n),Measure.map_map (ho n) (hTree _)]
    rfl
  have hTo : IsTightMeasureSet (range (fun n => (μ n).toMeasure.map (o n))) := by
    simpa only [hObsLaw,d,Function.comp_def] using hT
  obtain ⟨j,hj,Q₁,ν,hWeak,hν,hTreeLaw,hPair⟩ :=
    exists_raw_coupling_subsequence_of_observation_tight μ o ho hTo
  let Obs := OrdinaryContourCodingObservation×C(I×I,ℝ)
  let W := ((ℕ→Obs)×Obs)×(ℕ→StrictFiniteTree 0)
  let v (w : W) := (w.1.2).1
  have hv : Measurable v := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hVw := tendsto_probability_map_of_ae Q y (f ∘ code) hy (hf.comp hCode) hVa
  have hFstWeak : Tendsto (fun n => ((μ n).map (o n)).map Prod.fst) atTop (𝓝 (S.map f)) := by
    have hA (n : ℕ) : ((μ n).map (o n)).map Prod.fst = Q.map (y n) := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((μ n).toMeasure.map (o n)).map Prod.fst = Q.toMeasure.map (y n)
      rw [hObsLaw n]
      exact Measure.fst_map_prodMk (hy n) ((hd n).comp (hTree _))
    have hB : Q.map (f ∘ code) = S.map f := by
      apply ProbabilityMeasure.toMeasure_injective
      change Q.toMeasure.map (f ∘ code) = S.toMeasure.map f
      rw [← Measure.map_map hf hCode,hCodeLaw]
    simpa only [hA,hB] using hVw
  have hνF : ν.toMeasure.map Prod.fst = S.toMeasure.map f :=
    observed_first_limit_eq (fun n => (μ n).map (o n)) ν (S.map f) j hj hWeak hFstWeak
  have hvLaw : Q₁.toMeasure.map v = S.toMeasure.map f := by
    change Q₁.toMeasure.map (Prod.fst ∘ (Prod.snd ∘ Prod.fst)) = _
    rw [←Measure.map_map measurable_fst (measurable_snd.comp measurable_fst)]
    change (Q₁.toMeasure.map (fun p : W => p.1.2)).map Prod.fst = _
    rw [hν,hνF]
  obtain ⟨Q₂,hQ₁,hQ₂,hFibre⟩ := exists_observed_limit_augmentation Q₁ S f v hf hv hvLaw
  let k₀ := good ∘ j
  have hk₀ := hGood.comp hj
  let selectedSize := size ∘ k₀
  let raw (n : ℕ) (w : W×K) := w.1.2 n
  have hRaw (n : ℕ) : Measurable (raw n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
  have hRawLaw (n : ℕ) : Q₂.toMeasure.map (raw n) = strictFiniteBCTreeLaw (selectedSize n) := by
    change Q₂.toMeasure.map ((fun w => w.2 n) ∘ Prod.fst) = _
    have he : Measurable (fun w : W => w.2 n) := (measurable_pi_apply n).comp measurable_snd
    rw [←Measure.map_map he measurable_fst,hQ₁,hTreeLaw n]
    rfl
  have hConv : ∀ᵐ w ∂Q₂.toMeasure,
      Tendsto (fun n => o (j n) (raw n w)) atTop (𝓝 (f w.2,w.1.1.2.2)) := by
    have h := ae_of_ae_map (μ:=Q₂.toMeasure)
      (p:=fun w => Tendsto (fun n => o (j n) (w.2 n)) atTop (𝓝 w.1.2))
      measurable_fst.aemeasurable (by rw [hQ₁]; exact hPair)
    filter_upwards [h,hFibre] with w hw hw'
    have hEq : (f w.2,w.1.1.2.2) = w.1.1.2 := Prod.ext hw' rfl
    rwa [hEq]
  have hSizes := hSize.comp hk₀.tendsto_atTop
  have hRawSize := actual_size_ae Q₂.toMeasure selectedSize (fun n => hPos (k₀ n)) raw hRaw hRawLaw
  obtain ⟨l,hl,hGood₂⟩ := exists_subseq_ae_original_finite_contour_path_good Q₂.toMeasure selectedSize
    hSizes raw hRaw (fun n _ => hRawLaw n)
  let k := k₀ ∘ l
  let tree' := raw ∘ l
  let D (w : W×K) := w.1.1.2.2
  let code' : W×K → K := Prod.snd
  have hDA : Measurable D := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hJoint : ∀ᵐ w ∂Q₂.toMeasure,
      Tendsto (fun n => actualOrdinaryContourCodingObservation (size (k n)) (tree' n w))
        atTop (𝓝 (f (code' w))) ∧
      Tendsto (fun n => continuousActualOrdinaryProxyDistance F (size (k n)) (tree' n w))
        atTop (𝓝 (D w)) := by
    filter_upwards [hConv] with w hw
    exact ⟨(continuous_fst.continuousAt.tendsto.comp hw).comp hl.tendsto_atTop,
      (continuous_snd.continuousAt.tendsto.comp hw).comp hl.tendsto_atTop⟩
  have hL' : ∀ᵐ w ∂Q₂.toMeasure, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size (k n):ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree' n w) s-Z (code' w) s| < ε := by
    filter_upwards [hJoint] with w hw
    exact actual_ordinary_label_uniform_of_coding_observations _ _ _ _ hw.1
  refine ⟨k,hk₀.comp hl,_,_,Q₂.toMeasure,inferInstance,tree',code',D,
    fun n => hRaw (l n),measurable_snd,fun n => hRawLaw (l n),hQ₂,?_,?_,hL',?_⟩
  · have hEval : Continuous (fun p : C(I×I,ℝ)×(I×I) => p.1 p.2) := continuous_eval
    exact hEval.measurable.comp ((hDA.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hJoint] with w hw
    exact continuous_fst.continuousAt.tendsto.comp hw.1
  · filter_upwards [hJoint,hGood₂,hL',hRawSize] with w hJ hG hL hN
    have hN' (n : ℕ) : (tree' n w).val.1.numLeaves = size (k n) := hN (l n)
    have hSizeAlong : Tendsto (fun n => size (k n)) atTop atTop :=
      hSizes.comp hl.tendsto_atTop
    have hSizes' : Tendsto (fun n => (tree' n w).val.1.numLeaves) atTop atTop :=
      hSizeAlong.congr (fun n => (hN' n).symm)
    have hG' : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (size (k n)) (tree' n w) := hG
    have hGood' : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree' n w).val.1.numLeaves (tree' n w) := by
      filter_upwards [hG'] with n hn
      rw [hN']
      exact hn
    have hL' : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
        |(((tree' n w).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*
          actualOrdinaryContourLabelValue (tree' n w) s-Z (code' w) s| < ε := by
      intro ε hε
      have hLe : ∀ᶠ n in atTop, ∀ s : I,
          |((size (k n):ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue
            (tree' n w) s-Z (code' w) s| < ε := hL ε hε
      filter_upwards [hLe] with n hn
      rw [hN']
      exact hn
    have hErr := actual_ordinary_proxy_interpolation_uniform_error F (fun n => tree' n w)
      hSizes' hGood' (Z (code' w)) hL'
    intro ε hε
    filter_upwards [hErr (ε/2) (half_pos hε),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hJ.2 (ε/2) (half_pos hε))] with n hE hD
    intro s t
    let p : I×I := (s,t)
    let c := continuousActualOrdinaryProxyDistance F (size (k n)) (tree' n w)
    let r := ((size (k n):ℝ)+1)^(-(1/4:ℝ))*actualFiniteContourProxyDistance F (size (k n)) (tree' n w) s t
    have hE' : |c p-r| < ε/2 := by simpa only [hN'] using hE p
    have hDL : |c p-D w p| ≤ dist c (D w) := by
      simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f:=c) (g:=D w) p)
    have hD' : |c p-D w p| < ε/2 := hDL.trans_lt hD
    have hTri := abs_sub_le r (c p) (D w p)
    rw [abs_sub_comm r (c p)] at hTri
    change |r-D w p| < ε
    linarith only [hTri,hD',hE']

end WP.V5.Brownian.BC
