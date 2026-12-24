import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativePrefixSync
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! The literal full positive spectrum in (18.7) at its original PS scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set MeasureTheory Filter WP WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.EndpointCuts
open WP.V5.Stage1.SupercriticalActualRates WP.V5.Stage1.PruningRetainedStarComparison
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

/-- Rescale the same genuine finite spectrum from A_g to PS, preserving
its complete eigenvalue multiplicities. -/
def nativeSourceDenseSpectrumPoint (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 :=
  if h : 1 ≤ g ∧ 2 ≤ n then
    pointMeasureDilation (denseSpectrumScaleRatio (P := P) g n h.1 h.2)
      (nativeSourceSpectrumPointAg W hGraph S R g n X)
  else emptyPointMeasure

theorem native_source_dense_spectrum_point_measurable (g n : ℕ) :
    Measurable (nativeSourceDenseSpectrumPoint W hGraph S R g n) := by
  by_cases h : 1 ≤ g ∧ 2 ≤ n
  · let a := denseSpectrumScaleRatio (P := P) g n h.1 h.2
    have he : nativeSourceDenseSpectrumPoint W hGraph S R g n =
        fun X => pointMeasureDilation a (nativeSourceSpectrumPointAg W hGraph S R g n X) := by
      funext X
      rw [nativeSourceDenseSpectrumPoint,dite_eq_left h]
    rw [he]
    exact (pointMeasureDilation_continuous_fixed a).measurable.comp
      (native_source_spectrum_point_Ag_measurable W hGraph S R g n)
  · have he : nativeSourceDenseSpectrumPoint W hGraph S R g n = fun _ => emptyPointMeasure := by
      funext X
      rw [nativeSourceDenseSpectrumPoint,dite_eq_right h]
    rw [he]
    exact measurable_const

/-- An inclusive prefix is the spectral count of the same physical closed
operator, with its original PS scale. -/
theorem native_source_dense_spectrum_point_prefix (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) :
    (nativeSourceDenseSpectrumPoint W hGraph S R g n X).toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t : ℝ)/(physicalP*denseS P g n)} := by
  let a := denseSpectrumScaleRatio (P := P) g n hg hn
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hPS : 0 < physicalP*denseS P g n := mul_pos hP (dense_parameters_positive P g n hg hn).2.2.2.2
  have hAg : 0 < supercriticalScale P g n := by
    unfold supercriticalScale
    exact mul_pos hP (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g n hg hn)
      (dense_parameters_positive P g n hg hn).2.2.2.1))
  rw [nativeSourceDenseSpectrumPoint,dite_eq_left ⟨hg,hn⟩,pointMeasureDilation_toMeasure]
  change ((nativeSourceSpectrumPointAg W hGraph S R g n X).toMeasure.map
    (fun y : ℝ≥0 => a.val*y)) (Iic t) = _
  have hm : Measurable (fun y : ℝ≥0 => a.val*y) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm measurableSet_Iic]
  have hSet : (fun y : ℝ≥0 => a.val*y) ⁻¹' Iic t = Iic (t/a.val) := by
    ext y
    change a.val*y ≤ t ↔ y ≤ t/a.val
    rw [mul_comm,le_div_iff₀ a.property]
  rw [hSet,native_source_spectrum_point_Ag_prefix W hGraph S R g n hg hn hs X _ hAg]
  have ha : (a.val : ℝ) = physicalP*denseS P g n / supercriticalScale P g n :=
    Real.coe_toNNReal _ (div_nonneg hPS.le hAg.le)
  have hScale : ((t/a.val : ℝ≥0) : ℝ) / supercriticalScale P g n =
      (t:ℝ)/(physicalP*denseS P g n) := by
    rw [NNReal.coe_div,ha]
    field_simp [hAg.ne',hPS.ne']
  rw [hScale]

/-- The original (18.7) consumes the actual native cap law and the original
sharp comparison. The only explicitly deferred paper result is M.1. -/
theorem source_native_dense_spectral_poisson_of_sharp_error_scale
    {T : MulticurveTopology.{u,v,w,z} G H}
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
    (hG : SourceGraphCertificates W₀) (S₀ : SpectralGeometry H)
    (R₀ : AmbientSpectralRealization A S₀)
    (Slices : ClassicalBorderedSlices W₀) (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ =>
      Real.log ((n g : ℝ)+2) ^ (17/2 : ℝ) / (denseEpsilon g (n g)^3*denseS P g (n g))) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceDenseSpectrumPoint W₀ hG S₀ R₀ g (n g)) Q id := by
  let Q := poissonPointProcessLaw quadraticLengthIntensity
  have hQ := poissonPointProcessLaw_isPoisson quadraticLengthIntensity
  let c : ℝ := 1/(4*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : 2*Real.pi*c < 1 := by
    change 2*Real.pi*(1/(4*Real.pi)) < 1
    rw [mul_one_div,div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_pos]
  obtain ⟨hscale,hsub⟩ := q14_score_scale_and_subcubic_of_sharp_error_scale P n hn hw
  refine ⟨Q,hQ,?_⟩
  exact source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale_of_readout
    A T AC Cuts SB W₀ hG (nativeSourceDenseSpectrumPoint W₀ hG S₀ R₀)
    (native_source_dense_spectrum_point_prefix W₀ hG S₀ R₀)
    (native_source_dense_spectrum_point_measurable W₀ hG S₀ R₀) C MI RG hm1 n hn hw
    1 8 c one_pos le_rfl hc hcδ Q hQ
    (compact_mark_prefix_laws_from_native_cap_process_of_scale_limits A T AC Cuts W₀ Slices C MI n hn hscale hsub)

/-- The original persistence window implies the sharpened comparison
scale used by the native spectral Poisson proof. -/
theorem source_native_dense_spectral_poisson
    {T : MulticurveTopology.{u,v,w,z} G H}
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
    (hG : SourceGraphCertificates W₀) (S₀ : SpectralGeometry H)
    (R₀ : AmbientSpectralRealization A S₀)
    (Slices : ClassicalBorderedSlices W₀) (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceDenseSpectrumPoint W₀ hG S₀ R₀ g (n g)) Q id :=
  source_native_dense_spectral_poisson_of_sharp_error_scale AC Cuts W₀ hG S₀ R₀ Slices C MI RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)

end WP.V5.Stage1.PruningCapScoreComparison
