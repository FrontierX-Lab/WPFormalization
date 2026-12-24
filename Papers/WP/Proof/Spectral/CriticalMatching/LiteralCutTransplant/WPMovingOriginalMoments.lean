import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMomentTransfer
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingUpperMoments
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalLinearMomentUpper

/-! Original spectral moment bounds on the same physical cut catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Real WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.FunnelEnergyProof
open scoped UpperHalfPlane ENNReal _root_.Topology

/-- The uniform same-catalogue first and pair estimates used in (K.27). -/
def OriginalRetainedThresholdMoments
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (n : ℕ → ℕ)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (L : ℕ → ℝ) (Cpair : ℝ) : Prop :=
  ∀ᶠ g in atTop, ∀ t∈Ioo ((cuspScale g (n g))^2) (1/4:ℝ),
      Integrable (fun X => (retainedPantsPhysicalCount H (C g X) t:ℝ)) (wpProbability G g (n g)) ∧
      Integrable (fun X => ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ))
        (wpProbability G g (n g)) ∧
      ((1-L g)*((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t ≤
        ∫ X, (retainedPantsPhysicalCount H (C g X) t:ℝ) ∂wpProbability G g (n g)) ∧
      ((∫ X, ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ) ∂wpProbability G g (n g)) ≤
        Cpair*(cuspScale g (n g))^4/t^2)

/-- The original superlinear spectral-gap moment (16.10) on the actual WP
source, conditional on the retained (K.11) cut and (K.27) count estimates. -/
theorem wp_moving_superlinear_gap_moment_of_original_geometry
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
    (L : ℕ → ℝ) (hL : Tendsto L atTop (𝓝 0)) (Cpair : ℝ)
    (hEst : OriginalRetainedThresholdMoments n C L Cpair)
    (p : ℝ) (hp : 1<p) :
    Tendsto (fun g =>
      (∫ X, (1/4-sourceActualGap W hG g (n g) X)^p ∂wpProbability G g (n g))/
        (cuspScale g (n g))^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), edgeProfile y^p))) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hGd := wp_moving_actual_gap_ge_retained_of_original_trials T AC Cuts
    D.slices A.bordered D.native FF hs03 hG Q n hc hclog C hGood
  have hComparison := wp_moving_actual_moment_ge_retained hG Q n hPos C hMeas hGd p hp.le
  have hLow := wp_moving_retained_pants_rpow_liminf H n hc hPos hLog C hMeas L hL Cpair p hp hEst
  have hHigh := actual_source_superlinear_gap_moment_upper G H A B W D hG Q S R b FS BG J PC n hc hPos hLog p hp
  let K := edgeIntensityConstant*(∫ y in Ici (0:ℝ), edgeProfile y^p)
  let U (g : ℕ) := (∫ X, (1/4-sourceActualGap W hG g (n g) X)^p ∂wpProbability G g (n g))/
    (cuspScale g (n g))^2
  change Tendsto U atTop (𝓝 K)
  apply tendsto_order.mpr
  constructor
  · intro v hv
    let ε := (K-v)/4
    have hε : 0<ε := div_pos (sub_pos.mpr hv) (by norm_num)
    filter_upwards [hLow ε hε,hComparison ε hε] with g hl hc
    change v<U g
    change K-ε≤_ at hl
    change _≤U g+ε at hc
    dsimp only [ε] at hl hc
    linarith only [hl,hc,hv]
  · intro v hv
    let ε := (v-K)/2
    have hε : 0<ε := div_pos (sub_pos.mpr hv) (by norm_num)
    filter_upwards [hHigh ε hε] with g hg
    change U g≤K+ε at hg
    change U g<v
    dsimp only [ε] at hg
    linarith only [hg,hv]

/-- The original spectral logarithmic lower bound with bounded normalized
remainder. The same original retained cuts supply the trial and moment. -/
theorem wp_moving_log_gap_moment_lower_of_original_geometry
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)))
    (hGood : OriginalRetainedPantsGeometry T AC Cuts W n C)
    (L : ℕ → ℝ) (A₀ ρ Cpair : ℝ) (hρ : 0<ρ) (hP : 0≤Cpair)
    (hLoss : ∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A₀/(g:ℝ)^ρ)
    (hEst : OriginalRetainedThresholdMoments n C L Cpair) :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ g : ℕ in atTop,
      edgeIntensityConstant*log (1/(cuspScale g (n g))^2)-E ≤
        (∫ X, 1/4-sourceActualGap W hG g (n g) X ∂wpProbability G g (n g))/
          (cuspScale g (n g))^2 := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hGd := wp_moving_actual_gap_ge_retained_of_original_trials T AC Cuts
    D.slices A.bordered D.native FF hs03 hG Q n hc hclog C hGood
  have h := (wp_moving_actual_moment_ge_retained hG Q n hPos C hMeas hGd 1 le_rfl) 1 one_pos
  simp only [Real.rpow_one] at h
  obtain ⟨E,hE,hL⟩ := wp_moving_retained_pants_log_lower H n hc hPos hLog C hMeas L A₀ ρ Cpair hρ hP hLoss hEst
  refine ⟨E+1,by positivity,?_⟩
  filter_upwards [hL,h] with g h1 h2
  linarith only [h1,h2]

/-- The original logarithmic spectral-gap first moment (16.9), with
the literal leading coefficient and an O(c²) remainder. -/
theorem wp_moving_log_gap_moment_of_original_geometry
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
    ∃ E : ℝ, 0<E ∧ ∀ᶠ g : ℕ in atTop,
      |(∫ X, 1/4-sourceActualGap W hG g (n g) X ∂wpProbability G g (n g)) -
        edgeIntensityConstant*(cuspScale g (n g))^2*log (1/(cuspScale g (n g))^2)|≤
        E*(cuspScale g (n g))^2 := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  let χ (s : ℝ) := smoothTransition (2*s-1)
  have hLin : ContDiff ℝ (⊤:ℕ∞) (fun s : ℝ => 2*s-1) := by fun_prop
  have hχ : IsMomentCutoff χ := by
    refine ⟨smoothTransition.contDiff.comp hLin,?_,?_,?_⟩
    · exact fun s => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    · intro s hs
      exact smoothTransition.zero_of_nonpos (by linarith : 2*s-1≤0)
    · intro s hs
      exact smoothTransition.one_of_one_le (by linarith : 1≤2*s-1)
  obtain ⟨E₁,hE₁,hLow⟩ := wp_moving_log_gap_moment_lower_of_original_geometry
    A B W D T AC Cuts FF hs03 hG Q n hc hclog C hMeas hGood L A₀ ρ Cpair hρ hP hLoss hEst
  obtain ⟨E₂,hE₂,hHigh⟩ := actual_source_linear_gap_moment_upper
    G H A B W D hG Q S R b FS BG J PC n hc hPos hLog χ hχ
  refine ⟨E₁+E₂,add_pos hE₁ hE₂,?_⟩
  filter_upwards [hPos,hLow,hHigh] with g hg hl hh
  have hb : 0<(cuspScale g (n g))^2 := sq_pos_of_pos hg
  have hl' := (le_div_iff₀ hb).mp hl
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    nlinarith only [hl',hh,mul_nonneg hE₁.le hb.le,mul_nonneg hE₂.le hb.le]

#print axioms wp_moving_log_gap_moment_of_original_geometry
end WP.V5.Stage1.LiteralCutTransplant
