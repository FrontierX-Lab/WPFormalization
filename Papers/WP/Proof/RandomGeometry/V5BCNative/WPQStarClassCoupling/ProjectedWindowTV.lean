import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedSupportLaws
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBallTV

/-! Actual finite WP and infinite native q-star projected-window laws
agree in total variation up to the original raw coupling exception. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups NNReal Topology ENNReal

universe u v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry RootSourceAttachment PhysicalLabelCutoff
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.MeasuredGeometry WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource

/-- The original finite uniform marked law read on the actual projected
metric-area windows, with the total mass at each radius unnormalized. -/
def finiteProjectedWindowLaw {I : Type*} (F : ClassicalFiniteGeometrySource) (N : ℕ)
    (ρ : I → ℝ≥0) : Measure (I → CompactGHP) :=
  (strictMarkedLaw N).map (fun q i => (finiteProjectedReadout F).window (ρ i) q)

/-- The native q-star law on the same projected metric-area windows. -/
def nativeProjectedWindowLaw {I : Type*} (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (ρ : I → ℝ≥0) : Measure (I → CompactGHP) :=
  (supportedSeedLaw S).map (fun d i => (nativeProjectedReadout A).window (ρ i) d)

theorem finiteProjectedWindowLaw_probability {I : Type*} (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) (ρ : I → ℝ≥0) : IsProbabilityMeasure (finiteProjectedWindowLaw F N ρ) := by
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  have hf : Measurable (fun q : StrictMarkedCode => fun i => (finiteProjectedReadout F).window (ρ i) q) :=
    Measurable.of_eval (fun i => (finiteProjectedReadout F).measurable_window (ρ i))
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

theorem nativeProjectedWindowLaw_probability {I : Type*} (A : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (ρ : I → ℝ≥0) : IsProbabilityMeasure (nativeProjectedWindowLaw A S ρ) := by
  let _ : IsProbabilityMeasure (supportedSeedLaw S) := supportedSeedLaw_probability S he
  have hg : Measurable (fun d : SupportedSeed => fun i => (nativeProjectedReadout A).window (ρ i) d) :=
    Measurable.of_eval (fun i => (nativeProjectedReadout A).measurable_window (ρ i))
  exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance

/-- One successful original old ball bounds the total variation of the
joint actual projected window at any prescribed smaller radii. -/
theorem projected_window_tv_le_raw_failure_one_margin
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (Q : Measure CodeJoined) [IsProbabilityMeasure Q]
    (N : ℕ) (hN : 0 < N) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S)
    (r : ℝ≥0) (hPos : 0 < (r : ℝ)) (E : Set CodeJoined) (hE : MeasurableSet E)
    (hGood : ∀ᵐ p ∂Q, p ∉ E → ActualClassSmoothSuccess C F A r p)
    {I : Type*} (ρ : I → ℝ≥0) (hMargin : ∀ i, (ρ i : ℝ)+1 ≤ (r : ℝ)) :
    totalVariationDistance (finiteProjectedWindowLaw F N ρ) (nativeProjectedWindowLaw A S ρ) ≤ Q.real E := by
  let M := supportedJoinedLaw Q
  have hPush : M.map supportedJoinedInclusion = Q := supportedJoinedInclusion_map_eq Q N hN S he hc hs
  let _ : IsProbabilityMeasure M := by
    apply (Measure.isProbabilityMeasure_map_iff supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable).mp
    rw [hPush]
    infer_instance
  let f (q : StrictMarkedCode) (i : I) := (finiteProjectedReadout F).window (ρ i) q
  let g (d : SupportedSeed) (i : I) := (nativeProjectedReadout A).window (ρ i) d
  have hf : Measurable f := Measurable.of_eval (fun i => (finiteProjectedReadout F).measurable_window (ρ i))
  have hg : Measurable g := Measurable.of_eval (fun i => (nativeProjectedReadout A).measurable_window (ρ i))
  let U := supportedJoinedInclusion ⁻¹' E
  have hMatch : ∀ᵐ p ∂M, p ∉ U → (f ∘ supportedJoinedFiniteMark) p = (g ∘ supportedJoinedNativeMark) p := by
    rw [← hPush] at hGood
    filter_upwards [ae_of_ae_map supportedJoinedInclusion_measurableEmbedding.measurable.aemeasurable hGood] with p hp hpU
    funext i
    exact actual_projected_compact_eq_of_raw_success_one_margin C F A (supportedJoinedInclusion p) r (ρ i)
      hPos (hMargin i) (hp hpU) p.property.1 p.val.2.1 rfl p.property.2
  have hTV := map_tv_le_exception M (hf.comp measurable_supportedJoinedFiniteMark)
    (hg.comp measurable_supportedJoinedNativeMark) U hMatch
  rw [←Measure.map_map hf measurable_supportedJoinedFiniteMark,
    ←Measure.map_map hg measurable_supportedJoinedNativeMark,
    supportedJoinedLaw_finiteMark Q N hN S he hc hs,
    supportedJoinedLaw_nativeMark Q N hN S he hc hs] at hTV
  have hMU : M U = Q E := by
    rw [←Measure.map_apply supportedJoinedInclusion_measurableEmbedding.measurable hE,hPush]
  rw [show M.real U = Q.real E from congrArg ENNReal.toReal hMU] at hTV
  exact hTV

/-- One successful original old ball bounds the total variation of the
joint actual projected window at any prescribed smaller radii. -/
theorem projected_window_tv_le_raw_failure
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (Q : Measure CodeJoined) [IsProbabilityMeasure Q]
    (N : ℕ) (hN : 0 < N) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S)
    (r : ℝ≥0) (hPos : 0 < (r : ℝ)) (E : Set CodeJoined) (hE : MeasurableSet E)
    (hGood : ∀ᵐ p ∂Q, p ∉ E → ActualClassSmoothSuccess C F A r p)
    {I : Type*} (ρ : I → ℝ≥0) (hMargin : ∀ i, (ρ i : ℝ)+2+unitCuspCut < (r : ℝ)) :
    totalVariationDistance (finiteProjectedWindowLaw F N ρ) (nativeProjectedWindowLaw A S ρ) ≤ Q.real E := by
  exact projected_window_tv_le_raw_failure_one_margin C F A Q N hN S he hc hs r hPos E hE hGood ρ
    (fun i => by linarith [hMargin i, unitCuspCut_pos])

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The actual finite WP and native q-star joint clipped windows
converge in total variation throughout the subscale range of (Y.3).
The radius buffer is fixed in the original hyperbolic units. -/
theorem actual_wp_qstar_projected_joint_window_tv_one_margin :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (r : ℕ → ℝ≥0),
        Tendsto (fun k : ℕ => (r k : ℝ) / Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop (𝓝 0) →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (I : Type) (ρ : ℕ → I → ℝ≥0),
          (∀ᶠ k in atTop, 0 < (r k : ℝ) ∧ ∀ i, (ρ k i : ℝ)+1 ≤ (r k : ℝ)) →
          Tendsto (fun k => totalVariationDistance (finiteProjectedWindowLaw F (k+1) (ρ k))
            (nativeProjectedWindowLaw A S (ρ k))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_q_star_subscale_couplings (G := G) (H := H) (M := M)
    (hcomplete := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S r hSub ΩB _ νB _ BB hB Z hZ hScale I ρ hMargin
  obtain ⟨Q,E,_,hQ,hE,hZero,hGood⟩ := hCouple C F A B hs W D S r hSub ΩB νB BB hB Z hZ hScale
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hScale
  let (m : ℕ) : IsProbabilityMeasure (finiteProjectedWindowLaw F (m+1) (ρ m)) :=
    finiteProjectedWindowLaw_probability F (m+1) (by omega) (ρ m)
  let (m : ℕ) : IsProbabilityMeasure (nativeProjectedWindowLaw A S (ρ m)) :=
    nativeProjectedWindowLaw_probability A S hEscape (ρ m)
  apply squeeze_zero' (Eventually.of_forall (fun _ => totalVariationDistance_nonneg _ _)) ?_ hZero
  filter_upwards [hGood,hMargin] with m hm hSmall
  let _ : IsProbabilityMeasure (Q m) := (hQ m).1.1
  exact projected_window_tv_le_raw_failure_one_margin C F A (Q m) (m+1) (by omega) S hEscape
    (hQ m).1.2.1 (hQ m).1.2.2.2.1 (r m) hSmall.1 (E m) (hE m) hm (ρ m) hSmall.2

/-- The actual finite WP and native q-star joint clipped windows
converge in total variation throughout the subscale range of (Y.3).
The radius buffer is fixed in the original hyperbolic units. -/
theorem actual_wp_qstar_projected_joint_window_tv :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (r : ℕ → ℝ≥0),
        Tendsto (fun k : ℕ => (r k : ℝ) / Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop (𝓝 0) →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (I : Type) (ρ : ℕ → I → ℝ≥0),
          (∀ᶠ k in atTop, 0 < (r k : ℝ) ∧ ∀ i, (ρ k i : ℝ)+2+unitCuspCut < (r k : ℝ)) →
          Tendsto (fun k => totalVariationDistance (finiteProjectedWindowLaw F (k+1) (ρ k))
            (nativeProjectedWindowLaw A S (ρ k))) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, h⟩ := actual_wp_qstar_projected_joint_window_tv_one_margin
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ, hσ, ?_⟩
  intro C F A B hs W D S r hSub ΩB _ νB _ BB hB Z hZ hScale I ρ hMargin
  apply h C F A B hs W D S r hSub ΩB νB BB hB Z hZ hScale I ρ
  filter_upwards [hMargin] with k hk
  exact ⟨hk.1, fun i => by linarith [hk.2 i, unitCuspCut_pos]⟩

/-- The original fixed-fraction coupling estimate also holds for the
actual joint projected-area observations inside the same physical ball. -/
theorem actual_wp_qstar_fixed_alpha_projected_joint_window_tv_one_margin :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (α : ℝ), 0 < α → α ≤ 1 →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (I : Type) (ρ : ℕ → I → ℝ≥0),
          (∀ᶠ k in atTop, ∀ i, (ρ k i : ℝ)+1 ≤ α*Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) →
          limsup (fun k => totalVariationDistance (finiteProjectedWindowLaw F (k+1) (ρ k))
            (nativeProjectedWindowLaw A S (ρ k))) atTop ≤ K * twoThirds α := by
  obtain ⟨σ,hσ,K,hK,hCouple⟩ := actual_wp_q_star_fixed_alpha_couplings (G := G) (H := H) (M := M)
    (hcomplete := hc)
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F A B hs W D S α hα hα1 ΩB _ νB _ BB hB Z hZ hScale I ρ hMargin
  obtain ⟨Q,hQ,hRaw⟩ := hCouple C F A B hs W D S α hα hα1
  obtain ⟨_,hRate,hGood⟩ := hRaw ΩB νB BB hB Z hZ hScale
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hScale
  let r (k : ℕ) : ℝ≥0 := ⟨α*Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ)),
    mul_nonneg hα.le (Real.sqrt_nonneg _)⟩
  let E (k : ℕ) := couplingFailure (twoThirds α) α (k+2)
  let v (k : ℕ) := totalVariationDistance (finiteProjectedWindowLaw F (k+1) (ρ k))
    (nativeProjectedWindowLaw A S (ρ k))
  have hBound : ∀ᶠ k in atTop, v k ≤ (Q k).real (E k) := by
    filter_upwards [hGood,hMargin] with k hk hMargin'
    let _ : IsProbabilityMeasure (Q k) := (hQ k).1
    have hr : 0 < (r k : ℝ) := mul_pos hα
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
    exact projected_window_tv_le_raw_failure_one_margin C F A (Q k) (k+1) (by omega) S hEscape
      (hQ k).2.1 (hQ k).2.2.2.1 (r k) hr (E k) (measurableSet_couplingFailure _ _ _)
      hk (ρ k) hMargin'
  let (k : ℕ) : IsProbabilityMeasure (finiteProjectedWindowLaw F (k+1) (ρ k)) :=
    finiteProjectedWindowLaw_probability F (k+1) (by omega) (ρ k)
  let (k : ℕ) : IsProbabilityMeasure (nativeProjectedWindowLaw A S (ρ k)) :=
    nativeProjectedWindowLaw_probability A S hEscape (ρ k)
  have hL := Filter.limsup_le_limsup hBound
    (Filter.isCoboundedUnder_le_of_le atTop (fun k => totalVariationDistance_nonneg
      (finiteProjectedWindowLaw F (k+1) (ρ k)) (nativeProjectedWindowLaw A S (ρ k))))
    (isBoundedUnder_of_eventually_le (.of_forall fun k => by
      let _ : IsProbabilityMeasure (Q k) := (hQ k).1
      exact measureReal_le_one (μ := Q k)))
  exact hL.trans hRate

/-- The original fixed-fraction coupling estimate also holds for the
actual joint projected-area observations inside the same physical ball. -/
theorem actual_wp_qstar_fixed_alpha_projected_joint_window_tv :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (α : ℝ), 0 < α → α ≤ 1 →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
          ∀ (I : Type) (ρ : ℕ → I → ℝ≥0),
          (∀ᶠ k in atTop, ∀ i, (ρ k i : ℝ)+2+unitCuspCut < α*Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) →
          limsup (fun k => totalVariationDistance (finiteProjectedWindowLaw F (k+1) (ρ k))
            (nativeProjectedWindowLaw A S (ρ k))) atTop ≤ K * twoThirds α := by
  obtain ⟨σ, hσ, K, hK, h⟩ := actual_wp_qstar_fixed_alpha_projected_joint_window_tv_one_margin
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ, hσ, K, hK, ?_⟩
  intro C F A B hs W D S α hα hα1 ΩB _ νB _ BB hB Z hZ hScale I ρ hMargin
  apply h C F A B hs W D S α hα hα1 ΩB νB BB hB Z hZ hScale I ρ
  filter_upwards [hMargin] with k hk
  exact fun i => by linarith [hk i, unitCuspCut_pos]

end WP.V5.Brownian.BC.WPQStarClassCoupling
