import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.PhysicalGrowingCampbell
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMomentConsequences
import Papers.WP.Proof.Spectral.FixedEnergy.RarePantsMoments

/-! The original K.27 retained moment estimates reduce to the actual
measurable geometry and its expected first-cuff discard. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External WP.RandomGeometry WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.Local.CoreSL
open WP.V5.Critical.DisjointPants WP.V5.Stage1.FixedEnergy WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open Filter Set MeasureTheory ProbabilityTheory Real Asymptotics
open scoped _root_.Topology

universe u v w z

/-- The exact moving catalogue condition for first- and pair-count estimates. -/
def OriginalRetainedWindowCatalogue
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (n : ℕ → ℕ)
    (C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X)) :
    Prop :=
  ∀ᶠ g in atTop, ∀ t∈Ico ((cuspScale g (n g))^2) (1/4:ℝ),
    Measurable (fun X => retainedPantsPhysicalCount H (C g X) t) ∧
    ∀ (X : G.Moduli g (n g) (fun _=>0)),
      let Cₜ := (C g X).filter (fun γ => t≤1/4-modelEnergy (H.length γ))
      (∀ γ∈Cₜ, ∃ U : Finset (Fin (n g)), H.planarSide γ=some U ∧ U.card=2) ∧
      (∀ γ∈Cₜ, ∀ d∈Cₜ, γ≠d → T.disjoint γ d)

/-- The literal expected number of physically discarded cutoff pants,
relative to the original full physical expected count. -/
def OriginalRetainedWindowDiscard
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (n : ℕ → ℕ)
    (C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X))
    (L : ℕ → ℝ) : Prop :=
  ∀ᶠ g in atTop, ∀ t∈Ico ((cuspScale g (n g))^2) (1/4:ℝ),
    (∫ X, ((pantsEnergyCount H X (1/4-t)-retainedPantsPhysicalCount H (C g X) t:ℕ):ℝ)
        ∂wpProbability G g (n g)) ≤
      L g*(∫ X, (pantsEnergyCount H X (1/4-t):ℝ) ∂wpProbability G g (n g))

/-- The uniform same-catalogue estimates of K.27, including the lower endpoint. -/
def OriginalRetainedClosedThresholdMoments
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (n : ℕ → ℕ)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (L : ℕ → ℝ) (Cpair : ℝ) : Prop :=
  ∀ᶠ g in atTop, ∀ t∈Ico ((cuspScale g (n g))^2) (1/4:ℝ),
      Integrable (fun X => (retainedPantsPhysicalCount H (C g X) t:ℝ)) (wpProbability G g (n g)) ∧
      Integrable (fun X => ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ))
        (wpProbability G g (n g)) ∧
      ((1-L g)*((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t ≤
        ∫ X, (retainedPantsPhysicalCount H (C g X) t:ℝ) ∂wpProbability G g (n g)) ∧
      ((∫ X, ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ) ∂wpProbability G g (n g)) ≤
        Cpair*(cuspScale g (n g))^4/t^2)

/-- The original K.8 and ordered disjoint window integrals supply both
retained hypotheses of K.27 from the exact first discard and the genuine
measurable disjoint original catalogue. -/
theorem wp_moving_retained_closed_threshold_moments_of_expected_discard
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X))
    (L₀ : ℕ → ℝ) (A₀ ρ : ℝ) (hA₀ : 0≤A₀) (hρ : 0<ρ) (hρ' : ρ<1/2)
    (hL : ∀ᶠ g : ℕ in atTop, 0≤L₀ g ∧ L₀ g≤A₀/(g:ℝ)^ρ)
    (hCatalog : OriginalRetainedWindowCatalogue T n C)
    (hDiscard : OriginalRetainedWindowDiscard n C L₀) :
    ∃ (L : ℕ → ℝ) (A Cpair : ℝ), 0<A ∧ 0<Cpair ∧
      (∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A/(g:ℝ)^ρ) ∧
      OriginalRetainedClosedThresholdMoments n C L Cpair := by
  classical
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  obtain ⟨A,Cpair,hA,hCpair,hFull⟩ :=
    moving_edge_full_physical_first_pair_bounds T MI n hc hPos hLog ρ hρ hρ'
  let L (g : ℕ) := L₀ g+A*(g:ℝ)^(-ρ)
  have hRate : ∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g ≤ (A₀+A)/(g:ℝ)^ρ := by
    filter_upwards [hL] with g hg
    have hpow : (g:ℝ)^(-ρ)=((g:ℝ)^ρ)⁻¹ := rpow_neg (Nat.cast_nonneg g) _
    refine ⟨add_nonneg hg.1 (mul_nonneg hA.le (rpow_nonneg (Nat.cast_nonneg g) _)),?_⟩
    dsimp only [L]
    rw [hpow,←div_eq_mul_inv,add_div]
    linarith only [hg.2]
  refine ⟨L,A₀+A,Cpair,by linarith only [hA₀,hA],hCpair,hRate,?_⟩
  have hDecay : Tendsto (fun g : ℕ => A₀/(g:ℝ)^ρ) atTop (𝓝 0) := by
    have hG : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ).comp hG)).const_mul A₀
  have hN := weak_moving_cusps_tendsto n hPos hLog
  unfold OriginalRetainedClosedThresholdMoments
  unfold OriginalRetainedWindowCatalogue at hCatalog
  unfold OriginalRetainedWindowDiscard at hDiscard
  filter_upwards [hFull,hPos,hL,hCatalog,hDiscard,hN.eventually_ge_atTop (1:ℕ),
    hDecay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with g hFull hcg hL hCatalog hDiscard hng hLs
  intro t ht
  have ht₀ : 0<t := (sq_pos_of_pos hcg).trans_le ht.1
  let Ω := G.Moduli g (n g) (fun _=>0)
  let μ := wpProbability G g (n g)
  let F (X : Ω) := pantsEnergyCount H X (1/4-t)
  let Z (X : Ω) := retainedPantsPhysicalCount H (C g X) t
  let Q (X : Ω) := windowCount T X (edgeWaistCutoff t 1)
    (fun _ : Fin 2 => Icc (0:ℝ) (edgeWaistCutoff t 1))
  let V (X : Ω) := (Z X).descFactorial 2
  let B := ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t
  let e := A*(g:ℝ)^(-ρ)
  obtain ⟨hF,hFirst,hQ,hPair⟩ := hFull t ht
  obtain ⟨hZm,hGeo⟩ := hCatalog t ht
  have hDom (X : Ω) : Z X≤F X ∧ V X≤Q X :=
    retained_physical_count_le_full_and_disjoint_window T X (C g X) t ht₀ ht.2
      (hGeo X).1 (hGeo X).2
  have hZReal : Measurable (fun X => (Z X:ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hZm
  have hVReal : Measurable (fun X => (V X:ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k.descFactorial 2:ℝ))).comp hZm
  have hI : Integrable (fun X => (Z X:ℝ)) μ :=
    hF.mono' hZReal.aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hDom X).1)
  have hVI : Integrable (fun X => (V X:ℝ)) μ :=
    hQ.mono' hVReal.aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hDom X).2)
  have hPair' := integral_mono hVI hQ (fun X => (Nat.cast_le (α:=ℝ)).mpr (hDom X).2)
  refine ⟨hI,hVI,?_,hPair'.trans hPair⟩
  have heq : (fun X => ((F X-Z X:ℕ):ℝ)) = fun X => (F X:ℝ)-(Z X:ℝ) :=
    funext fun X => Nat.cast_sub (hDom X).1
  have hDrop := hDiscard t ht
  change (∫ X, ((F X-Z X:ℕ):ℝ) ∂μ)≤L₀ g*(∫ X,(F X:ℝ) ∂μ) at hDrop
  rw [heq,integral_sub hF hI] at hDrop
  have hMean : (1-L₀ g)*(∫ X,(F X:ℝ) ∂μ)≤∫ X,(Z X:ℝ) ∂μ := by linarith only [hDrop]
  have hLower : (1-e)*B≤∫ X,(F X:ℝ) ∂μ := by
    have h1 := (abs_le.mp hFirst).1
    change -(e*B)≤(∫ X,(F X:ℝ) ∂μ)-B at h1
    linarith only [h1]
  have hL₁ : L₀ g≤1 := hL.2.trans hLs.le
  have he : 0≤e := by dsimp only [e]; positivity
  have hB : 0≤B := by
    have hn : (1:ℝ)≤n g := by exact_mod_cast hng
    have hk : 0≤edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
    have ht : 0≤edgeProfileTailLength t := ENNReal.toReal_nonneg
    dsimp only [B]
    exact mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn)) (Nat.cast_nonneg _)) hk) ht
  calc
    _ = (1-(L₀ g+e))*B := by dsimp only [L,e,B]; ring
    _ ≤ ((1-L₀ g)*(1-e))*B := by
      apply mul_le_mul_of_nonneg_right _ hB
      nlinarith only [mul_nonneg hL.1 he]
    _ ≤ (1-L₀ g)*(∫ X,(F X:ℝ) ∂μ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLower (sub_nonneg.mpr hL₁)
    _ ≤ _ := hMean

/-- The open-lower-window specialization used by the layer-cake argument. -/
theorem wp_moving_retained_threshold_moments_of_expected_discard
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X))
    (L₀ : ℕ → ℝ) (A₀ ρ : ℝ) (hA₀ : 0≤A₀) (hρ : 0<ρ) (hρ' : ρ<1/2)
    (hL : ∀ᶠ g : ℕ in atTop, 0≤L₀ g ∧ L₀ g≤A₀/(g:ℝ)^ρ)
    (hCatalog : OriginalRetainedWindowCatalogue T n C)
    (hDiscard : OriginalRetainedWindowDiscard n C L₀) :
    ∃ (L : ℕ → ℝ) (A Cpair : ℝ), 0<A ∧ 0<Cpair ∧
      (∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A/(g:ℝ)^ρ) ∧
      OriginalRetainedThresholdMoments n C L Cpair := by
  obtain ⟨L, A, Cpair, hA, hPair, hRate, hClosed⟩ :=
    wp_moving_retained_closed_threshold_moments_of_expected_discard T MI n hc hclog C L₀ A₀ ρ
      hA₀ hρ hρ' hL hCatalog hDiscard
  refine ⟨L, A, Cpair, hA, hPair, hRate, ?_⟩
  filter_upwards [hClosed] with g hg
  intro t ht
  exact hg t ⟨ht.1.le, ht.2⟩

/-- The complete original large-moment clauses, with their variance and
probability consequences. The retained first/pair bounds are deductions
from the literal physical Campbell integral and expected discard. -/
theorem wp_moving_large_gap_moments_of_expected_discard
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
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
    (L₀ : ℕ → ℝ) (A₀ ρ : ℝ) (hA₀ : 0≤A₀) (hρ : 0<ρ) (hρ' : ρ<1/2)
    (hL : ∀ᶠ g : ℕ in atTop, 0≤L₀ g ∧ L₀ g≤A₀/(g:ℝ)^ρ)
    (hCatalog : OriginalRetainedWindowCatalogue T n C)
    (hDiscard : OriginalRetainedWindowDiscard n C L₀) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    (∃ E₀ : ℝ, 0<E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g-edgeIntensityConstant*(c g)^2*log (1/(c g)^2)|≤E₀*(c g)^2) ∧
    (∀ p : ℝ, 1<p → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p)))) ∧
    (0<K₂ ∧ Tendsto (fun g => variance (E g) (wpProbability G g (n g))/(K₂*(c g)^2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
        (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0)) := by
  obtain ⟨L,A₁,Cpair,_,hCpair,hLoss,hEst⟩ :=
    wp_moving_retained_threshold_moments_of_expected_discard T MI n hc hclog C L₀ A₀ ρ hA₀ hρ hρ'
      hL hCatalog hDiscard
  have hL₀ : Tendsto L atTop (𝓝 0) := by
    apply squeeze_zero' (hLoss.mono fun _ h => h.1) (hLoss.mono fun _ h => h.2)
    have hG : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ).comp hG)).const_mul A₁
  exact ⟨wp_moving_log_gap_moment_of_original_geometry A B W D T AC Cuts FF hs03 hG Q
      S R b FS BG J PC n hc hclog C hMeas hGood L A₁ ρ Cpair hρ hCpair.le hLoss hEst,
    fun p hp => wp_moving_superlinear_gap_moment_of_original_geometry A B W D T AC Cuts FF hs03 hG Q
      S R b FS BG J PC n hc hclog C hMeas hGood L hL₀ Cpair hEst p hp,
    wp_moving_gap_variance_and_relative_concentration A B W D T AC Cuts FF hs03 hG Q
      S R b FS BG J PC n hc hclog C hMeas hGood L A₁ ρ Cpair hρ hCpair.le hLoss hEst⟩

#print axioms wp_moving_large_gap_moments_of_expected_discard
end WP.V5.Stage1.LiteralCutTransplant
