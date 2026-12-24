import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalMomentIntegration

/-! Original (K.24) for every fixed positive real power and all thresholds
in the original range. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

private theorem physical_model_moment_mean_eq_integral
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p b : ℝ) (hb : 0 < b) (hb₄ : b ≤ 1/4)
    (L : ℝ) (hL : 0 < L) (hB : ∀ x, |momentCutoffDerivative χ p x| ≤ L) :
    IntegrableOn (fun t => t^(p-1)*(∫ y in Ioi (0:ℝ),momentCutoffDerivative χ p (edgeProfile y/t))) (Ioc b (1/2:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), (edgeProfile y)^p*χ (edgeProfile y/b)) =
      ∫ t in Ioc b (1/2:ℝ), t^(p-1)*(∫ y in Ioi (0:ℝ),momentCutoffDerivative χ p (edgeProfile y/t)) := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let E (y : ℝ) := edgeProfile (max 0 y)
  let D (y : ℝ) (j : ℕ) := if j=0 then E y else 0
  have hE : Continuous E :=
    edgeProfile_continuousOn.comp_continuous (continuous_const.max continuous_id)
      (fun y => mem_Ici.mpr (le_max_left 0 y))
  have hD (j : ℕ) : Measurable (fun y => D y j) := by
    by_cases hj : j = 0
    · simpa only [D,ite_eq_left hj] using hE.measurable
    · simpa only [D,ite_eq_right hj] using (measurable_const : Measurable (fun _ : ℝ => (0:ℝ)))
  have hDB (y : ℝ) (j : ℕ) : 0 ≤ D y j ∧ D y j ≤ 1/4 := by
    by_cases hj : j = 0
    · simpa only [D,ite_eq_left hj] using
        ⟨(edgeProfile_bounds (max 0 y) (le_max_left _ _)).1.le,
          (edgeProfile_bounds (max 0 y) (le_max_left _ _)).2⟩
    · simp only [D,ite_eq_right hj,le_refl,true_and]
      norm_num
  have hFin (y q : ℝ) (hq : 0 < q) : {j | q ≤ D y j}.Finite := by
    refine (finite_singleton 0).subset ?_
    intro j hj
    by_contra hh
    have hne : j ≠ 0 := fun h => hh h
    change q ≤ D y j at hj
    rw [show D y j = 0 from ite_eq_right hne] at hj
    exact hq.not_ge hj
  have hTsum (f : ℝ → ℝ) (hf : f 0 = 0) (y : ℝ) :
      (∑' j,f (D y j)) = f (E y) := by
    rw [tsum_eq_single (0:ℕ) (fun j hj => by simp only [D,ite_eq_right hj,hf])]
    simp only [D,ite_eq_left rfl]
  have hEv : E =ᵐ[ν] edgeProfile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact congrArg edgeProfile (max_eq_right (mem_Ioi.mp hy).le)
  have hEnvC : Continuous physicalTraceEnvelope :=
    (smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)).div_const _
  have hI : Integrable (fun y => ∑' j,physicalTraceEnvelope (D y j/b)) ν := by
    apply (integrable_edge_physical_test _ hEnvC (1/4) (by norm_num) physicalTraceEnvelope_zero b hb).congr
    filter_upwards [hEv] with y hy
    have hz : (fun x : ℝ => physicalTraceEnvelope (x/b)) 0 = 0 := by
      simp only [zero_div]
      exact physicalTraceEnvelope_zero 0 (by norm_num)
    simpa only [hy] using (hTsum (fun x => physicalTraceEnvelope (x/b)) hz y).symm
  obtain ⟨_,hI',hID⟩ := physical_moment_mean_eq_integral ν D hD hDB hFin χ hχ p b hb hb₄ L hL hB hI
  have hM : (∫ y,∑' j,(D y j)^p*χ (D y j/b) ∂ν) = ∫ y in Ioi (0:ℝ), (edgeProfile y)^p*χ (edgeProfile y/b) := by
    apply integral_congr_ae
    filter_upwards [hEv] with y hy
    have hz : (fun x : ℝ => x^p*χ (x/b)) 0 = 0 := by
      simp only [zero_div,hχ.2.2.1 0 (by norm_num),mul_zero]
    simpa only [hy] using hTsum (fun x => x^p*χ (x/b)) hz y
  have hF (t : ℝ) :
      (∫ y,∑' j,momentCutoffDerivative χ p (D y j/t) ∂ν) =
        ∫ y in Ioi (0:ℝ),momentCutoffDerivative χ p (edgeProfile y/t) := by
    apply integral_congr_ae
    filter_upwards [hEv] with y hy
    have hz : (fun x : ℝ => momentCutoffDerivative χ p (x/t)) 0 = 0 := by
      simp only [zero_div]
      exact moment_cutoff_derivative_eq_zero_of_lt χ hχ p 0 (by norm_num)
    simpa only [hy] using hTsum (fun x => momentCutoffDerivative χ p (x/t)) hz y
  dsimp only at hI' hID
  simpa only [hM,hF] using And.intro hI' hID

/-- The exact expectation of the physical positive full-multiplicity
weight, with a single genus-power error for the entire threshold range. -/
theorem actual_source_physical_positive_moment_cutoff_mean_uniform {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p : ℝ) (hp : 0 < p) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ t ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        let μ := wpProbability G g (n g)
        let M (X : G.Moduli g (n g) (fun _=>0)) :=
          physicalSpectralStatistic S X (fun d => d^p*χ (d/t))
        Integrable M μ ∧
        |(∫ X,M X ∂μ)-((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*
          (∫ y in Ioi (0:ℝ), (edgeProfile y)^p*χ (edgeProfile y/t))| ≤ C*(g:ℝ)^(-ρ) := by
  let φ := momentCutoffDerivative χ p
  obtain ⟨L,hL,hB⟩ := moment_cutoff_derivative_bounded χ hχ p
  have hS := moment_cutoff_derivative_smooth χ hχ p
  have hZero (x : ℝ) (h : x < 1/2 ∨ 1 < x) : φ x = 0 :=
    h.elim (moment_cutoff_derivative_eq_zero_of_lt χ hχ p x) (moment_cutoff_derivative_eq_zero_of_gt χ hχ p x)
  obtain ⟨ρ,C,hρ,hC,h⟩ := actual_source_signed_fixed_physical_trace_mean G H A B W D S R b FS BG J PC
    n hc hPos hLog φ hS hZero L hL hB
  refine ⟨ρ,C/p,hρ,div_pos hC hp,?_⟩
  filter_upwards [h,hPos] with g hg hcg t ht
  have ht₀ := (sq_pos_of_pos hcg).trans_le ht.1
  have ht₂ : t ≤ 1/2 := ht.2.trans (by norm_num)
  let μ := wpProbability G g (n g)
  let : IsFiniteMeasure μ := WP.RandomGeometry.wpProbability_isFinite G g (n g)
  let α := ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant
  let err := C*(g:ℝ)^(-ρ)
  let ν := (volume : Measure ℝ).restrict (Ioc t (1/2:ℝ))
  let E (s : ℝ) := ∫ X,physicalSpectralStatistic S X (fun d=>φ (d/s)) ∂μ
  let m (s : ℝ) := ∫ y in Ioi (0:ℝ), φ (edgeProfile y/s)
  have hEnv := (hg t ⟨ht.1,ht.2.trans (by norm_num)⟩).1
  obtain ⟨hM,hEI,hId⟩ := physical_moment_mean_eq_integral μ (physicalSpectralDeficit S)
    (physicalSpectralDeficit_measurable S g (n g)) (physicalSpectralDeficit_bounds S)
    (fun X d hd => physicalSpectralDeficit_finite_ge S R X d hd) χ hχ p t ht₀ ht.2 L hL hB hEnv
  obtain ⟨hmI,hmId⟩ := physical_model_moment_mean_eq_integral χ hχ p t ht₀ ht.2 L hL hB
  refine ⟨hM,?_⟩
  change |(∫ X,physicalSpectralStatistic S X (fun d => d^p*χ (d/t)) ∂μ)-α*
    (∫ y in Ioi (0:ℝ),(edgeProfile y)^p*χ (edgeProfile y/t))| ≤ _
  have hId' : (∫ X,physicalSpectralStatistic S X (fun d => d^p*χ (d/t)) ∂μ) =
      ∫ s in Ioc t (1/2:ℝ), s^(p-1)*E s := hId
  rw [hId',hmId,← integral_const_mul]
  have hEI' : Integrable (fun s => s^(p-1)*E s) ν := hEI
  have hmI' : Integrable (fun s => α*(s^(p-1)*m s)) ν := hmI.const_mul α
  rw [← integral_sub hEI' hmI']
  have hBound (s : ℝ) (hs : s ∈ Ioc t (1/2:ℝ)) :
      |s^(p-1)*E s-α*(s^(p-1)*m s)| ≤ err*s^(p-1) := by
    have hs' : 0 < s := ht₀.trans hs.1
    have h := (hg s ⟨ht.1.trans hs.1.le,hs.2.trans (by norm_num)⟩).2.2
    rw [show s^(p-1)*E s-α*(s^(p-1)*m s) = s^(p-1)*(E s-α*m s) by ring,
      abs_mul,abs_of_nonneg (rpow_nonneg hs'.le _),mul_comm err]
    exact mul_le_mul_of_nonneg_left h (rpow_nonneg hs'.le _)
  have hWI : IntegrableOn (fun s => s^(p-1)) (Ioc t (1/2:ℝ)) := by
    have hW : ContinuousOn (fun s => s^(p-1)) (Icc t (1/2:ℝ)) :=
      continuousOn_id.rpow_const (fun _ hs => Or.inl (ht₀.trans_le hs.1).ne')
    exact hW.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hWBound : (∫ s in Ioc t (1/2:ℝ), s^(p-1)) ≤ 1/p := by
    rw [← intervalIntegral.integral_of_le ht₂,integral_rpow (Or.inl (by linarith : (-1:ℝ)<p-1)),
      sub_add_cancel]
    apply div_le_div_of_nonneg_right _ hp.le
    have h := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hp.le
    rw [one_rpow] at h
    linarith only [h,rpow_nonneg ht₀.le p]
  calc
    _ ≤ ∫ s,|s^(p-1)*E s-α*(s^(p-1)*m s)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ s,err*s^(p-1) ∂ν :=
      setIntegral_mono_on (hEI'.sub hmI').abs (hWI.const_mul err) measurableSet_Ioc hBound
    _ = err*(∫ s in Ioc t (1/2:ℝ),s^(p-1)) := integral_const_mul _ _
    _ ≤ err*(1/p) := mul_le_mul_of_nonneg_left hWBound (by dsimp only [err]; positivity)
    _ = _ := by dsimp only [err]; ring

end WP.V5.Spectral.ActualMeanCorrection
