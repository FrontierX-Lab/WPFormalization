import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMesoscopicRawLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualSmoothBallObservation
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Attachment

/-! The unscaled BC endpoint and the exact moving-radius measured TV
bounds of Proposition Y.3 on the original finite and infinite laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

universe v w

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGeometry PhysicalLabelCutoff WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel FiniteUniformRootMark FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization
open GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.QuotientClassBorel WP.V5.Local.WindowProjective
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

private theorem wpSmoothBallLaw_probability (B : SourceBundle M hc) (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (D : ClassicalFiniteWPDictionary B N hs W F) (r : ℝ≥0) :
    IsProbabilityMeasure (wpSmoothBallLaw B C N hs r) := by
  rw [wpSmoothBallLaw_eq_strictMark B C F N hN hs W D r]
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact (Measure.isProbabilityMeasure_map_iff (measurable_finiteSmoothBall C r F).aemeasurable).mpr
    inferInstance

/-- Proposition Y.3 on the true smooth native closed-ball laws, keeping
the physical mark, ambient metric and unnormalized area of each window. -/
theorem actual_wp_qstar_smooth_ball_tv_at_original_radii :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ*BB ⟨t.val,t.property.1⟩ ω) →
        let V (k : ℕ) (r : ℝ≥0) := totalVariationDistance
          (wpSmoothBallLaw B C (k+1) (hs k) r)
          ((supportedSeedLaw S).map (starSmoothBall C r A))
        (∀ (α : ℝ) (hα : 0 < α), α ≤ 1 →
          limsup (fun k : ℕ => V k
            ⟨α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
              mul_nonneg hα.le (Real.sqrt_nonneg _)⟩) atTop ≤ K * twoThirds α) ∧
        (∀ r : ℕ → ℝ≥0,
          Tendsto (fun k : ℕ => (r k : ℝ)/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun k => V k (r k)) atTop (𝓝 0)) := by
  obtain ⟨σ,hσ,K,hK,hAlpha⟩ := actual_wp_q_star_fixed_alpha_couplings
    (G := G) (H := H) (M := M) (hcomplete := hc)
  obtain ⟨τ,_,hSubscale⟩ := actual_wp_q_star_subscale_couplings
    (G := G) (H := H) (M := M) (hcomplete := hc)
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath V
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBB Z hZ hPath
  let (k : ℕ) (r : ℝ≥0) : IsProbabilityMeasure (wpSmoothBallLaw B C (k+1) (hs k) r) :=
    wpSmoothBallLaw_probability B C F (k+1) (by omega) (hs k) (W k) (D k) r
  let _ : IsProbabilityMeasure (supportedSeedLaw S) := supportedSeedLaw_probability S hEscape
  let (r : ℝ≥0) : IsProbabilityMeasure ((supportedSeedLaw S).map (starSmoothBall C r A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_starSmoothBall C r A).aemeasurable).mpr inferInstance
  have hNonneg (k : ℕ) (r : ℝ≥0) : 0 ≤ V k r := totalVariationDistance_nonneg _ _
  constructor
  · intro α hα hα1
    obtain ⟨Q,hQ,hBrownian⟩ := hAlpha C F A B hs W D S α hα hα1
    obtain ⟨_,hRate,hGood⟩ := hBrownian ΩB νB BB hBB Z hZ hPath
    let r (k : ℕ) : ℝ≥0 := ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
      mul_nonneg hα.le (Real.sqrt_nonneg _)⟩
    let E (k : ℕ) := couplingFailure (twoThirds α) α (k+2)
    have hBound : ∀ᶠ k in atTop, V k (r k) ≤ (Q k).real (E k) := by
      filter_upwards [hGood] with k hk
      let _ : IsProbabilityMeasure (Q k) := (hQ k).1
      rw [show V k (r k) = totalVariationDistance (wpSmoothBallLaw B C (k+1) (hs k) (r k))
        ((supportedSeedLaw S).map (starSmoothBall C (r k) A)) from rfl,
        wpSmoothBallLaw_eq_strictMark B C F (k+1) (by omega) (hs k) (W k) (D k)]
      exact smooth_ball_tv_le_class_coupling_failure C (r k) F A (Q k) (k+1) (by omega)
        S hEscape (hQ k).2.1 (hQ k).2.2.2.1 (E k) (measurableSet_couplingFailure _ _ _) hk
    exact (Filter.limsup_le_limsup hBound
      (Filter.isCoboundedUnder_le_of_le atTop (fun k => hNonneg k (r k)))
      (isBoundedUnder_of_eventually_le (.of_forall fun k => by
        let _ : IsProbabilityMeasure (Q k) := (hQ k).1
        exact measureReal_le_one (μ := Q k)))).trans hRate
  · intro r hSub
    let Z' (ω : ΩB) : Path := scalePath (τ/σ) (Z ω)
    have hZ' : AEMeasurable Z' νB := (measurable_scalePath _).comp_aemeasurable hZ
    have hPath' : ∀ᵐ ω ∂νB, ∀ t : Time, (Z' ω).val t = τ*BB ⟨t.val,t.property.1⟩ ω := by
      filter_upwards [hPath] with ω hω t
      change (τ/σ)*(Z ω).val t = _
      rw [hω t]
      field_simp [hσ.ne']
    obtain ⟨Q,E,_,hQ,hE,hZero,hGood⟩ :=
      hSubscale C F A B hs W D S r hSub ΩB νB BB hBB Z' hZ' hPath'
    apply squeeze_zero' (Eventually.of_forall (fun k => hNonneg k (r k))) ?_ hZero
    filter_upwards [hGood] with k hk
    let _ : IsProbabilityMeasure (Q k) := (hQ k).1.1
    rw [show V k (r k) = totalVariationDistance (wpSmoothBallLaw B C (k+1) (hs k) (r k))
      ((supportedSeedLaw S).map (starSmoothBall C (r k) A)) from rfl,
      wpSmoothBallLaw_eq_strictMark B C F (k+1) (by omega) (hs k) (W k) (D k)]
    exact smooth_ball_tv_le_class_coupling_failure C (r k) F A (Q k) (k+1) (by omega)
      S hEscape (hQ k).1.2.1 (hQ k).1.2.2.2.1 (E k) (hE k) hk

/-- Original finite WP area-root and infinite q-star compact measured
window laws at every deterministic radius in Proposition Y.3. The
underlying same-sample coupling also preserves the smooth structures. -/
theorem actual_wp_qstar_ball_tv_at_original_radii :
    ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ*BB ⟨t.val,t.property.1⟩ ω) →
        let V (k : ℕ) (r : ℝ≥0) := totalVariationDistance
          ((wpGHPLaw C B 0 ((k+1)+2) (hs k)).map (fun x => measuredBall x r))
          ((infiniteClassLaw A S).map (fun x => measuredBall x r))
        (∀ (α : ℝ) (hα : 0 < α), α ≤ 1 →
          limsup (fun k : ℕ => V k
            ⟨α * Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
              mul_nonneg hα.le (Real.sqrt_nonneg _)⟩) atTop ≤ K * twoThirds α) ∧
        (∀ r : ℕ → ℝ≥0,
          Tendsto (fun k : ℕ => (r k : ℝ)/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
          Tendsto (fun k => V k (r k)) atTop (𝓝 0)) := by
  obtain ⟨σ,hσ,K,hK,hSmooth⟩ := actual_wp_qstar_smooth_ball_tv_at_original_radii
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath V
  obtain ⟨hAlpha,hSub⟩ := hSmooth C F A B hs W D S ΩB νB BB hBB Z hZ hPath
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBB Z hZ hPath
  let (k : ℕ) (r : ℝ≥0) : IsProbabilityMeasure (wpSmoothBallLaw B C (k+1) (hs k) r) :=
    wpSmoothBallLaw_probability B C F (k+1) (by omega) (hs k) (W k) (D k) r
  let _ : IsProbabilityMeasure (supportedSeedLaw S) := supportedSeedLaw_probability S hEscape
  let (r : ℝ≥0) : IsProbabilityMeasure ((supportedSeedLaw S).map (starSmoothBall C r A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_starSmoothBall C r A).aemeasurable).mpr inferInstance
  let Vₛ (k : ℕ) (r : ℝ≥0) := totalVariationDistance
    (wpSmoothBallLaw B C (k+1) (hs k) r) ((supportedSeedLaw S).map (starSmoothBall C r A))
  have hBound (k : ℕ) (r : ℝ≥0) : V k r ≤ Vₛ k r := by
    have h := event_tv_map_le (wpSmoothBallLaw B C (k+1) (hs k) r)
      ((supportedSeedLaw S).map (starSmoothBall C r A)) (forgetNativeSmoothBall C r)
      (measurable_forgetNativeSmoothBall C r)
    rw [wpSmoothBallLaw_forget,starSmoothBallLaw_forget] at h
    exact h
  have hNonneg (k : ℕ) (r : ℝ≥0) : 0 ≤ V k r := by
    let _ := (Measure.isProbabilityMeasure_map_iff
      (measurable_forgetNativeSmoothBall C r).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure (wpSmoothBallLaw B C (k+1) (hs k) r))
    let _ := (Measure.isProbabilityMeasure_map_iff
      (measurable_forgetNativeSmoothBall C r).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure ((supportedSeedLaw S).map (starSmoothBall C r A)))
    have h := totalVariationDistance_nonneg
      ((wpSmoothBallLaw B C (k+1) (hs k) r).map (forgetNativeSmoothBall C r))
      (((supportedSeedLaw S).map (starSmoothBall C r A)).map (forgetNativeSmoothBall C r))
    rw [wpSmoothBallLaw_forget,starSmoothBallLaw_forget] at h
    exact h
  constructor
  · intro α hα hα1
    let r (k : ℕ) : ℝ≥0 := ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
      mul_nonneg hα.le (Real.sqrt_nonneg _)⟩
    have hOne (k : ℕ) : Vₛ k (r k) ≤ 1 := by
      let μ := wpSmoothBallLaw B C (k+1) (hs k) (r k)
      let ν := (supportedSeedLaw S).map (starSmoothBall C (r k) A)
      apply totalVariationDistance_le
      intro U _
      change |μ.real U - ν.real U| ≤ 1
      have hμ0 : 0 ≤ μ.real U := measureReal_nonneg
      have hμ1 : μ.real U ≤ 1 := measureReal_le_one
      have hν0 : 0 ≤ ν.real U := measureReal_nonneg
      have hν1 : ν.real U ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (Filter.limsup_le_limsup (.of_forall (fun k => hBound k (r k)))
      (Filter.isCoboundedUnder_le_of_le atTop (fun k => hNonneg k (r k)))
      (isBoundedUnder_of_eventually_le (.of_forall hOne))).trans (hAlpha α hα hα1)
  · intro r hR
    exact squeeze_zero' (.of_forall (fun k => hNonneg k (r k))) (.of_forall (fun k => hBound k (r k)))
      (hSub r hR)

/-- The original unscaled finite area-rooted WP laws converge on the
whole measured proper GHP space. The limiting law is explicitly the
BC Corollary 22 marked triangle with its complete decoration and pinned
spine, pushed through the actual infinite graft on the same source. -/
theorem actual_unscaled_wp_weak_of_BC_star_source :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ*BB ⟨t.val,t.property.1⟩ ω) →
        let U (k : ℕ) : ProbabilityMeasure ProperGHP := ⟨wpGHPLaw C B 0 ((k+1)+2) (hs k),
          realFiniteWPRawLaw_probability C F B (k+1) (by omega) (hs k) (W k) (D k)⟩
        ∃ hν : IsProbabilityMeasure (infiniteClassLaw A S),
          let ν : ProbabilityMeasure ProperGHP := ⟨infiniteClassLaw A S,hν⟩
          Tendsto U atTop (𝓝 ν) ∧
          ν.toMeasure = (infiniteCompleteDecorationLaw.prod S.probability).bind (completeClassKernel A) := by
  obtain ⟨σ,hσ,_,_,hTV⟩ := actual_wp_qstar_ball_tv_at_original_radii
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hp U
  have hEscape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hBB Z hZ hp
  refine ⟨infiniteClassLaw_probability C A S hEscape, ?_,
    (actual_complete_source_class_law C A S hEscape).symm⟩
  let ν : ProbabilityMeasure ProperGHP := ⟨infiniteClassLaw A S,infiniteClassLaw_probability C A S hEscape⟩
  apply proper_law_tendsto_of_measured_ball_tv U (fun _ => ν) ν tendsto_const_nhds
  intro r _
  have hPow : Tendsto (fun k : ℕ => Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hScale : Tendsto (fun k : ℕ => (r:ℝ)/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hPow
  simpa only [ProbabilityMeasure.toMeasure_map, U, ν, ProbabilityMeasure.coe_mk] using
    (hTV C F A B hs W D S ΩB νB BB hBB Z hZ hp).2 (fun _ => (r : ℝ≥0))
      (by simpa only [NNReal.coe_natCast] using hScale)

end WP.V5.Brownian.BC.WPQStarClassCoupling
