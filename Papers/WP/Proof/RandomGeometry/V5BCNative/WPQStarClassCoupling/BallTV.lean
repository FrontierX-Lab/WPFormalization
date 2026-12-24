import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.Subscale
import Papers.WP.Proof.Local.SphereFamilyEndpoint.ActualSphereBall
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.Targets.WPBallSampling

/-! Fixed-radius total variation on the actual finite and infinite BC class
marginals. The joint good event already carries the original measured ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry SmoothNativeBalls
open FiniteUniformRootMark FiniteAnySidePriorProposal FiniteMarkedBorel FiniteWPAreaLaw
open InfiniteAreaClassLaw QInfiniteRealization InfiniteGraftBorel GraftRealizationProposal
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.QuotientClassBorel WP.V5.Local.AreaRootedClasses WP.V5.Local.AreaRootedBalls
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SurfaceRooting

private theorem kernel_le_one (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (p : CodeJoined) (D : Set (ProperGHP × ProperGHP)) :
    jointClassKernel C F R p D ≤ 1 := by
  unfold jointClassKernel
  cases hs : splitJoined p with
  | inl a => simp
  | inr a =>
    change livePairKernel C F R a D ≤ 1
    unfold livePairKernel
    split
    · exact (measure_mono (subset_univ D)).trans (by simp)
    · simp

private theorem coupled_disagreement_mass_bound (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (r : ℝ≥0)
    (Q : Measure CodeJoined) (A : Set CodeJoined) (hA : MeasurableSet A)
    (hg : ∀ᵐ p ∂Q, p ∉ A → ActualClassSmoothSuccess C F R r p)
    (D : Set (ProperGHP × ProperGHP)) (hD : MeasurableSet D)
    (hD' : ∀ x y, measuredBall x r = measuredBall y r → (x,y) ∉ D) :
    classCoupling C F R Q D ≤ Q A := by
  rw [classCoupling, Measure.bind_apply hD (measurable_jointClassKernel C F R).aemeasurable]
  have hpoint : ∀ᵐ p ∂Q, jointClassKernel C F R p D ≤ A.indicator (fun _ => (1:ℝ≥0∞)) p := by
    filter_upwards [hg] with p hp
    by_cases hpa : p ∈ A
    · rw [indicator_of_mem hpa]
      exact kernel_le_one C F R p D
    · obtain ⟨hq,d,hd,RI,_hnc,_ha,hkern,hrel⟩ := hp hpa
      obtain ⟨e,he,hm,_⟩ := hrel
      have hball : measuredBall (finiteMarkedClass C F ⟨p.1.1.1,hq⟩) r =
          measuredBall (nativeClass C (attachSource d p.2.2) RI) r := by
        unfold finiteMarkedClass nativeClass
        rw [measuredBall_mk_proved,measuredBall_mk_proved]
        exact Quot.sound ⟨e,he,hm⟩
      rw [indicator_of_notMem hpa,hkern,Measure.dirac_apply' _ hD,indicator_of_notMem (hD' _ _ hball)]
  calc
    _ ≤ ∫⁻ p, A.indicator (fun _ => (1:ℝ≥0∞)) p ∂Q := lintegral_mono_ae hpoint
    _ = _ := by rw [lintegral_indicator_const hA,one_mul]

/-- The actual coupled finite and infinite ball marginals differ in total
variation by at most the mass of the already identified raw bad event. -/
theorem measured_ball_tv_le_class_coupling_failure (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (r : ℝ≥0)
    (Q : Measure CodeJoined) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure (classCoupling C F R Q)] (A : Set CodeJoined) (hA : MeasurableSet A)
    (hg : ∀ᵐ p ∂Q, p ∉ A → ActualClassSmoothSuccess C F R r p) :
    totalVariationDistance
      (((classCoupling C F R Q).map Prod.fst).map (fun x => measuredBall x r))
      (((classCoupling C F R Q).map Prod.snd).map (fun x => measuredBall x r)) ≤ Q.real A := by
  let π := classCoupling C F R Q
  have hm : Measurable (fun x : ProperGHP => measuredBall x r) := measurable_properClosedBall r
  apply totalVariationDistance_le
  intro U hU
  let I := (fun p : ProperGHP × ProperGHP => measuredBall p.1 r) ⁻¹' U
  let J := (fun p : ProperGHP × ProperGHP => measuredBall p.2 r) ⁻¹' U
  have hi : MeasurableSet I := hU.preimage (hm.comp measurable_fst)
  have hj : MeasurableSet J := hU.preimage (hm.comp measurable_snd)
  have hab : π (I \ J) ≤ Q A :=
    coupled_disagreement_mass_bound C F R r Q A hA hg (I \ J) (hi.diff hj) (by
      intro x y hEq hxy
      apply hxy.2
      change measuredBall y r ∈ U
      rw [←hEq]
      exact hxy.1)
  have hba : π (J \ I) ≤ Q A :=
    coupled_disagreement_mass_bound C F R r Q A hA hg (J \ I) (hj.diff hi) (by
      intro x y hEq hxy
      apply hxy.2
      change measuredBall x r ∈ U
      rw [hEq]
      exact hxy.1)
  have hm1 : π I ≤ π J+Q A := by
    have hsub : I⊆J∪(I \ J) := by
      intro x hx
      by_cases h : x∈J
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hab))
  have hm2 : π J ≤ π I+Q A := by
    have hsub : J⊆I∪(J \ I) := by
      intro x hx
      by_cases h : x∈I
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hba))
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top π J,measure_ne_top Q A⟩) hm1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top π I,measure_ne_top Q A⟩) hm2
  rw [ENNReal.toReal_add (measure_ne_top π J) (measure_ne_top Q A)] at h1
  rw [ENNReal.toReal_add (measure_ne_top π I) (measure_ne_top Q A)] at h2
  rw [Measure.map_map hm measurable_fst,Measure.map_map hm measurable_snd,
    Measure.map_apply (hm.comp measurable_fst) hU,Measure.map_apply (hm.comp measurable_snd) hU]
  change |(π I).toReal-(π J).toReal|≤(Q A).toReal
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} (B : SourceBundle A hc)

private theorem wp_class_ball_readout (C : QuotientClassicalGeometry) (g n : ℕ)
    (hs : WP.Stable g n) (r : ℝ≥0) :
    (wpGHPLaw C B g n hs).map (fun x => measuredBall x r) = wpBallLaw B C g n hs r := by
  have hm : Measurable (fun x : ProperGHP => measuredBall x r) := measurable_properClosedBall r
  have hfun : (fun x : ProperGHP => measuredBall x r) ∘ quotientClass C =
      (fun Γ => quotientBall C Γ r) := funext (fun Γ => measuredBall_quotientClass C Γ r)
  rw [wpGHPLaw, Measure.map_map hm (measurable_quotientClass C),hfun,wpBallLaw_eq_rooted_surface_pushforward]

/-- Fixed-radius TV of the native area-rooted infinite Budd–Curien
class law from the same original finite WP spheres. The source dictionary
and one ordinary Brownian path realization are explicit normal inputs. -/
theorem actual_wp_native_qstar_ball_tv : ∃ σ : ℝ, 0<σ ∧
    ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
      (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
      (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
      (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
      ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
        IsProbabilityMeasure (infiniteClassLaw R S) ∧
        ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw B C 0 ((k+1)+2) (hs k) r)
          ((infiniteClassLaw R S).map (fun x => measuredBall x r))) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_wp_q_star_subscale_couplings (G := G) (H := H) (M := A) (hcomplete := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F R S hs W D ΩB _ νB _ BB hB Z hZ hr
  have hPow : Tendsto (fun k : ℕ => Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hScale (r : ℝ≥0) : Tendsto (fun k : ℕ => (r:ℝ)/Real.sqrt (Real.sqrt ((k+2:ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hPow
  refine ⟨?_,?_⟩
  · obtain ⟨Q,A',h,hQ,_,_,_⟩ := hCouple C F R B hs W D S (fun _ => 0) (hScale 0) ΩB νB BB hB Z hZ hr
    rw [←(hQ 0).2.2.2]
    let _ : IsProbabilityMeasure (classCoupling C F R (Q 0)) := (hQ 0).2.1
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  · intro r
    obtain ⟨Q,A',h,hQ,hA,hzero,hGood⟩ := hCouple C F R B hs W D S (fun _ => r) (hScale r) ΩB νB BB hB Z hZ hr
    let (k : ℕ) : IsProbabilityMeasure (wpBallLaw B C 0 ((k+1)+2) (hs k) r) :=
      wpBallLaw_isProbability B C 0 ((k+1)+2) (hs k) r (WP.V5.FiniteMean.actual_wp_mass_nonzero 0 ((k+1)+2) (hs k))
    let _ : IsProbabilityMeasure (infiniteClassLaw R S) := by
      rw [←(hQ 0).2.2.2]
      let _ : IsProbabilityMeasure (classCoupling C F R (Q 0)) := (hQ 0).2.1
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure ((infiniteClassLaw R S).map (fun x => measuredBall x r)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_properClosedBall r).aemeasurable).mpr inferInstance
    apply squeeze_zero' (Eventually.of_forall (fun _ => totalVariationDistance_nonneg _ _)) ?_ hzero
    filter_upwards [hGood] with k hk
    let _ : IsProbabilityMeasure (Q k) := (hQ k).1.1
    let _ : IsProbabilityMeasure (classCoupling C F R (Q k)) := (hQ k).2.1
    have hb := measured_ball_tv_le_class_coupling_failure C F R r (Q k) (A' k) (hA k) hk
    rw [(hQ k).2.2.1,(hQ k).2.2.2,wp_class_ball_readout B] at hb
    exact hb

end WP.V5.Brownian.BC.WPQStarClassCoupling
