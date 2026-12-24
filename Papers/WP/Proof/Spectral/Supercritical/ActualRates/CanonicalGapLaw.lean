import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CanonicalSpectrumLaw

/-! The survival clause of (17.3) for the original, unsplit spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter Set MeasureTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.V5.Stage1.ActualSourceNoncompact
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.External.HyperbolicPacking WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint
open scoped NNReal ENNReal _root_.Topology

section Pointwise

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

/-- Below one quarter, a void in the full positive point measure is exactly
the original strict gap event on the same cusped surface. -/
theorem native_scaled_gap_gt_iff (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0)
    (ha : 0 < supercriticalScale P g n) (ht : (t : ℝ) / supercriticalScale P g n < 1 / 4) :
    (t : ℝ) < supercriticalScale P g n * sourceActualGap W hGraph g n X ↔
      (nativeSourceSpectrumPointAg W hGraph S R g n X).count ℝ≥0 (nnrealPrefixWindow t) = 0 := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let F := literalFamily W hGraph g n hs
  let cert := native_low_counting_certificate W hGraph S R hs X
  let ξ := packageMeasure _ (actualLowVariable F X) cert
  have hGap : firstGap ξ = sourceActualGap W hGraph g n X := by
    rw [sourceActualGap, dite_eq_left hs]
    exact WP.V5.Stage1.CriticalActualGap.firstGap_actual_measure
      (F.lift X).group (F.graph X) cert
      (actual_source_cusp_not_compact W g n hs X (by omega))
  rw [← hGap, mul_comm (supercriticalScale P g n), ← div_lt_iff₀ ha,
    WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void ξ _ ht]
  have hPrefix : (nativeSourceSpectrumPointAg W hGraph S R g n X).toMeasure (Iic t) =
      ξ.toMeasure {e | e.val ≤ (t : ℝ) / supercriticalScale P g n} := by
    exact native_source_spectrum_point_Ag_prefix W hGraph S R g n hg hn hs X t ha
  rw [← hPrefix, ← show (nnrealPrefixWindow t).carrier = Iic t from rfl,
    PointMeasure.count_spec, Nat.cast_eq_zero]

end Pointwise

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
  (hGraph : SourceGraphCertificates W) (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

include Cuts in
/-- The bounded-density spectral law (17.2) and survival clause of (17.3)
with the paper's finite-cut M.1 result as their explicit upstream premise. -/
theorem source_native_supercritical_spectral_and_survival_of_finite_cut_m1
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    (∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g)) Q id) ∧
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun g => wpProbability G g (n g)
        {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2)))) := by
  obtain ⟨Q, hQ, hLaw⟩ := source_native_supercritical_spectral_poisson_of_finite_cut_m1
    A T AC Cuts W hGraph S R C MI RG hm1 n hn M hM hDensity
  refine ⟨⟨Q,hQ,hLaw⟩, ?_⟩
  intro t ht
  have h := source_gap_survival_of_Ag_spectrum_readout W hGraph n hn
    (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g))
    (fun g => native_source_spectrum_point_Ag_measurable W hGraph S R g (n g))
    (fun g hg hk X u ha hu => native_scaled_gap_gt_iff W hGraph S R g (n g) hg hk X u ha hu)
    Q hQ hLaw t ht
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp h).congr'
  refine Eventually.of_forall (fun g => ?_)
  let _ := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end WP.V5.Stage1.SupercriticalActualRates
