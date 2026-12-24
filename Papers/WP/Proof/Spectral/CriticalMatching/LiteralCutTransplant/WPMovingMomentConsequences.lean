import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The variance and concentration consequences of Corollary 16.3. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LiteralCutTransplant

open Filter Real Set MeasureTheory ProbabilityTheory
open scoped _root_.Topology

/-- The logarithmic first moment is o(c), and its ratio to c² tends to
infinity. Both assertions retain the sharp bounded normalized remainder. -/
theorem moving_log_mean_normalizations (c M : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hPos : ∀ᶠ g in atTop, 0<c g)
    (κ E : ℝ) (hκ : 0<κ)
    (hM : ∀ᶠ g in atTop, |M g-κ*(c g)^2*log (1/(c g)^2)|≤E*(c g)^2) :
    Tendsto (fun g => M g/c g) atTop (𝓝 0) ∧
      Tendsto (fun g => M g/(c g)^2) atTop atTop := by
  let ℓ g := log (1/(c g)^2)
  have hcR : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc,hPos⟩
  have hPair : Tendsto (fun g => κ*c g*ℓ g) atTop (𝓝 0) := by
    have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r:=1) one_pos).comp hcR).const_mul (-2*κ)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hPos] with g hg
    simp only [Function.comp_apply,Real.rpow_one,ℓ,one_div,log_inv,log_pow]
    ring
  have hU : Tendsto (fun g => E*c g) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul E
  have hDiff : Tendsto (fun g => M g/c g-κ*c g*ℓ g) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hU
    filter_upwards [hM,hPos] with g hm hg
    have he : M g/c g-κ*c g*ℓ g=(M g-κ*(c g)^2*ℓ g)/c g := by field_simp
    rw [Real.norm_eq_abs,he,abs_div,abs_of_nonneg hg.le]
    apply (div_le_iff₀ hg).mpr
    calc
      _ ≤ E*(c g)^2 := hm
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · have h := hDiff.add hPair
    rw [zero_add] at h
    exact h.congr fun g => by ring
  · have hB : Tendsto (fun g => (c g)^2) atTop (𝓝[>] (0:ℝ)) := by
      have h := hc.pow 2
      rw [zero_pow (by decide : (2:ℕ)≠0)] at h
      exact tendsto_nhdsWithin_iff.mpr ⟨h,hPos.mono fun _ hg => sq_pos_of_pos hg⟩
    have hℓ : Tendsto ℓ atTop atTop := by
      have hinv : Tendsto (fun g => ((c g)^2)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp hB
      have hfun : Tendsto (fun g => log ((c g)^2)⁻¹) atTop atTop :=
        tendsto_log_atTop.comp hinv
      simpa only [ℓ,one_div] using hfun
    have hLower : Tendsto (fun g => κ*ℓ g-E) atTop atTop := by
      apply tendsto_atTop.mpr
      intro v
      filter_upwards [hℓ.eventually (eventually_ge_atTop ((v+E)/κ))] with g hg
      have h := (div_le_iff₀ hκ).mp hg
      linarith only [h]
    apply tendsto_atTop_mono' _ _ hLower
    filter_upwards [hM,hPos] with g hm hg
    have hb : 0<(c g)^2 := sq_pos_of_pos hg
    apply (le_div_iff₀ hb).mpr
    have hl := (abs_le.mp hm).1
    dsimp only [ℓ]
    linarith only [hl]

/-- The variance limit follows from the original normalized second moment
and the logarithmic first moment itself, on the varying probability spaces. -/
theorem moving_gap_variance_of_exact_moments {Ω : ℕ → Type*} [∀ g, MeasurableSpace (Ω g)]
    (μ : ∀ g, Measure (Ω g)) (D : ∀ g, Ω g→ℝ) (c : ℕ → ℝ)
    (hProb : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g))
    (hLp : ∀ᶠ g in atTop, MemLp (D g) 2 (μ g))
    (hPos : ∀ᶠ g in atTop, 0<c g)
    (hM : Tendsto (fun g => (∫ x, D g x ∂μ g)/c g) atTop (𝓝 0))
    (K : ℝ) (hTwo : Tendsto (fun g => (∫ x, (D g x)^2 ∂μ g)/(c g)^2) atTop (𝓝 K)) :
    Tendsto (fun g => variance (D g) (μ g)/(c g)^2) atTop (𝓝 K) := by
  have hMeanSq := hM.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at hMeanSq
  have hBoth := hTwo.sub hMeanSq
  rw [sub_zero] at hBoth
  apply hBoth.congr'
  filter_upwards [hProb,hLp,hPos] with g hp hl hc
  let _ := hp
  rw [variance_eq_sub hl]
  change (∫ x, (D g x)^2 ∂μ g)/(c g)^2-((∫ x, D g x ∂μ g)/c g)^2 =
    ((∫ x,(D g x)^2 ∂μ g)-(∫ x,D g x ∂μ g)^2)/(c g)^2
  rw [div_pow,sub_div]

/-- The true mean is much larger than c², so the physical upper-tail
bound yields the paper's convergence in probability relative to the mean. -/
theorem moving_gap_relative_concentration_of_log_mean_and_tail {Ω : ℕ → Type*}
    [∀ g, MeasurableSpace (Ω g)]
    (μ : ∀ g, Measure (Ω g)) (D : ∀ g, Ω g→ℝ) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hPos : ∀ᶠ g in atTop, 0<c g)
    (hM₁ : Tendsto (fun g => (∫ x,D g x ∂μ g)/c g) atTop (𝓝 0))
    (hM₂ : Tendsto (fun g => (∫ x,D g x ∂μ g)/(c g)^2) atTop atTop)
    (ρ C K : ℝ) (hρ : 0<ρ)
    (hTail : ∀ᶠ g in atTop, ∀ v∈Icc ((c g)^2) (1/4:ℝ),
      (μ g).real {x | v≤D g x}≤K*(c g)^2/v+C*(g:ℝ)^(-ρ)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
      (μ g).real {x | ε≤D g x/(∫ y,D g y ∂μ g)}) atTop (𝓝 0) := by
  intro ε hε
  let M (g : ℕ) := ∫ x,D g x ∂μ g
  have hM : Tendsto M atTop (𝓝 0) := by
    have h := hM₁.mul hc
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hPos] with g hg
    exact div_mul_cancel₀ _ hg.ne'
  have hUpper : Tendsto (fun g => K/ε*(M g/(c g)^2)⁻¹+C*(g:ℝ)^(-ρ)) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hM₂).const_mul (K/ε)
    have h2 := ((tendsto_rpow_neg_atTop hρ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop)).const_mul C
    simpa only [zero_add,mul_zero,Function.comp_apply] using h1.add h2
  have hSmall : ∀ᶠ g in atTop, ε*M g<1/4 := by
    have h := hM.const_mul ε
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hUpper
  filter_upwards [hPos,hTail,hM₂.eventually (eventually_ge_atTop (1/ε)),hSmall] with g hg hBound hBig hSmall
  have hb : 0<(c g)^2 := sq_pos_of_pos hg
  have hCut : (c g)^2≤ε*M g := by
    have h := (le_div_iff₀ hb).mp hBig
    have h' := mul_le_mul_of_nonneg_left h hε.le
    rw [←mul_assoc,mul_one_div_cancel hε.ne',one_mul] at h'
    exact h'
  have hM₀ : 0<M g := pos_of_mul_pos_right (hb.trans_le hCut) hε.le
  change (μ g).real {x | ε≤D g x/M g}≤_
  rw [show {x | ε≤D g x/M g}={x | ε*M g≤D g x} from
    Set.ext fun x => le_div_iff₀ hM₀]
  exact (hBound (ε*M g) ⟨hCut,hSmall.le⟩).trans_eq (by field_simp [hb.ne',hε.ne',hM₀.ne'])

end WP.V5.Stage1.LiteralCutTransplant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory ProbabilityTheory Real WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalActualGap
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.HeckeTailMomentProof WP.V5.Spectral.HeckeProfileProof
open scoped UpperHalfPlane ENNReal _root_.Topology

/-- The exact variance asymptotic and convergence in probability relative to
the mean in Corollary 16.3, on the same physical source. -/
theorem wp_moving_gap_variance_and_relative_concentration
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)))
    (hGood : OriginalRetainedPantsGeometry T AC Cuts W n C)
    (L : ℕ → ℝ) (A₀ ρ Cpair : ℝ) (hρ : 0<ρ) (hP : 0≤Cpair)
    (hLoss : ∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A₀/(g:ℝ)^ρ)
    (hEst : OriginalRetainedThresholdMoments n C L Cpair) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    0<K₂ ∧
    Tendsto (fun g => variance (E g) (wpProbability G g (n g))/
      (K₂*(cuspScale g (n g))^2)) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
      (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0) := by
  dsimp only
  let c (g : ℕ) := cuspScale g (n g)
  let Ω (g : ℕ) := G.Moduli g (n g) (fun _=>0)
  let μ (g : ℕ) := wpProbability G g (n g)
  let E (g : ℕ) (X : Ω g) := 1/4-sourceActualGap W hG g (n g) X
  let M (g : ℕ) := ∫ X,E g X ∂μ g
  let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
  have hκ : 0<edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  obtain ⟨D₀,_,hM⟩ := wp_moving_log_gap_moment_of_original_geometry A B W D T AC Cuts FF hs03 hG Q
    S R b FS BG J PC n hc hclog C hMeas hGood L A₀ ρ Cpair hρ hP hLoss hEst
  obtain ⟨hM₁,hM₂⟩ := moving_log_mean_normalizations c M hc hPos edgeIntensityConstant D₀ hκ hM
  have hK : 0<K₂ := by
    apply mul_pos hκ
    let ν := (volume : Measure ℝ).restrict (Ici 0)
    let f (y : ℝ) := (edgeProfile y)^2
    have hfi : Integrable f ν := by
      simpa only [f,ν,IntegrableOn,Real.rpow_two] using (actual_edge_profile_rpow_integrable 2 (by norm_num))
    apply (integral_pos_iff_support_of_nonneg (fun y => sq_nonneg (edgeProfile y)) hfi).mpr
    have hSub : Icc (0:ℝ) 1 ⊆ Function.support f := by
      intro y hy
      exact (sq_pos_of_pos (edgeProfile_bounds y hy.1).1).ne'
    have hVol : 0<ν (Icc (0:ℝ) 1) := by
      change 0<((volume:Measure ℝ).restrict (Ici 0)) (Icc 0 1)
      rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr Icc_subset_Ici_self,Real.volume_Icc]
      norm_num
    exact hVol.trans_le (measure_mono hSub)
  have h₂ : Tendsto (fun g => (∫ X,(E g X)^2 ∂μ g)/(c g)^2) atTop (𝓝 K₂) := by
    simpa only [E,μ,c,K₂,Real.rpow_two] using
      wp_moving_superlinear_gap_moment_of_original_geometry A B W D T AC Cuts FF hs03 hG Q S R b
        FS BG J PC n hc hclog C hMeas hGood L
        (by
          apply squeeze_zero' (hLoss.mono fun _ h => h.1) (hLoss.mono fun _ h => h.2)
          have u : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
          simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
            (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ).comp u)).const_mul A₀)
        Cpair hEst 2 (by norm_num)
  have hD : ∀ᶠ g : ℕ in atTop, IsProbabilityMeasure (μ g) ∧
      Measurable (E g) ∧ ∀ X, E g X ∈ Icc (0:ℝ) (1/4) := by
    filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hg hg₂
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hn : 0<n g := by
      by_contra! h
      have hz : n g=0 := by omega
      simp only [cuspScale,hz,Nat.cast_zero,zero_div,lt_irrefl] at hg
    have he : sourceActualGap W hG g (n g) = firstGap ∘ sourceActualPoint W hG Q g (n g) :=
      funext (positive_cusp_source_gap_eq_firstGap hG Q g (n g) hs hn)
    refine ⟨positive_cusps_probability G g (n g) hs (by omega),?_,?_⟩
    · dsimp only [E]
      rw [he]
      exact measurable_const.sub (firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g (n g)))
    · intro X
      have h := firstGap_bounds (sourceActualPoint W hG Q g (n g) X)
      change 0≤1/4-sourceActualGap W hG g (n g) X ∧
        1/4-sourceActualGap W hG g (n g) X≤1/4
      rw [congrFun he X]
      exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hLp : ∀ᶠ g : ℕ in atTop, MemLp (E g) 2 (μ g) := by
    filter_upwards [hD] with g hd
    let _ := hd.1
    exact memLp_of_bounded (Eventually.of_forall hd.2.2) hd.2.1.aestronglyMeasurable _
  have hUnnormalized := moving_gap_variance_of_exact_moments μ E c (hD.mono fun _ h => h.1) hLp hPos hM₁ K₂ h₂
  have hVar := hUnnormalized.div_const K₂
  rw [div_self hK.ne'] at hVar
  refine ⟨hK,?_,?_⟩
  · simpa only [div_div,mul_comm ((c _)^2) K₂] using hVar
  · let χ (s : ℝ) := smoothTransition (2*s-1)
    have hLin : ContDiff ℝ (⊤:ℕ∞) (fun s : ℝ => 2*s-1) := by fun_prop
    have hχ : IsMomentCutoff χ := by
      refine ⟨smoothTransition.contDiff.comp hLin,?_,?_,?_⟩
      · exact fun s => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
      · intro s hs
        exact smoothTransition.zero_of_nonpos (by linarith : 2*s-1≤0)
      · intro s hs
        exact smoothTransition.one_of_one_le (by linarith : 1≤2*s-1)
    obtain ⟨σ,C₁,K₁,hσ,_,_,hTail⟩ := actual_source_physical_gap_tail_bound G H A B W D hG Q S R b
      FS BG J PC n hc hPos hLog χ hχ
    have hbound : ∀ᶠ g : ℕ in atTop, ∀ v∈Icc ((c g)^2) (1/4:ℝ),
        (μ g).real {X | v≤E g X}≤K₁*(c g)^2/v+C₁*(g:ℝ)^(-σ) := by
      filter_upwards [hTail] with g hg
      exact fun v hv => (hg v hv).2.1.trans (hg v hv).2.2
    intro ε hε
    have h := moving_gap_relative_concentration_of_log_mean_and_tail μ E c hc hPos hM₁ hM₂
      σ C₁ K₁ hσ hbound ε hε
    apply h.congr'
    filter_upwards [hD,hPos,hM₂.eventually (eventually_ge_atTop (1:ℝ))] with g hd hg hm
    have hMpos : 0<M g := by
      have h₀ := (le_div_iff₀ (sq_pos_of_pos hg)).mp hm
      exact (sq_pos_of_pos hg).trans_le (by simpa only [one_mul] using h₀)
    change (μ g).real {X | ε≤E g X/M g} = (μ g).real {X | ε≤|E g X/M g|}
    congr 1
    ext X
    rw [mem_ofPred_eq,mem_ofPred_eq,abs_of_nonneg (div_nonneg (hd.2.2 X).1 hMpos.le)]

#print axioms wp_moving_gap_variance_and_relative_concentration
end WP.V5.Stage1.LiteralCutTransplant
