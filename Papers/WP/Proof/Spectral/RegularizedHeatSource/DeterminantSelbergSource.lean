import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergDerivativeAbelian
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantFixedSmallTime
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantFixedLargeTime

/-! The real Selberg limit of Appendix V.5 on the same physical WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include hGraph E hE in
/-- The actual signed zero-subtracted orbital integral exists at large
times, as a consequence of the fixed-surface exponential moment. -/
theorem actual_wp_orbital_heat_fixed_large_integrable {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    IntegrableOn (fun t : ℝ => ((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t) (Ioi 1) := by
  obtain ⟨δ,hδ,hI⟩ := actual_wp_orbital_heat_fixed_large_moment W hGraph E hE hs X
  let f (t : ℝ) := ((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t
  have hc : ContinuousOn f (Ioi 1) := by
    have hO := (actual_wp_orbital_heat_time_continuousOn W X).mono
      (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
    have hR := Complex.continuous_re.comp_continuousOn hO
    exact (hR.sub continuousOn_const).div continuousOn_id (fun _ ht => (zero_lt_one.trans ht).ne')
  apply hI.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have hExp : 1 ≤ Real.exp (δ*t) := Real.one_le_exp (mul_nonneg hδ.le (zero_lt_one.trans ht').le)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) hExp

include hGraph E hE in
/-- The literal right derivative of the original Selberg Euler product
exists and is positive. Its logarithm is the Euler constant minus the
exact source orbital integral. -/
theorem actual_wp_selberg_euler_right_derivative {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    Tendsto (fun s : ℝ => actualOrientedSelbergEulerReal (sourceLift W g n hs X).group s/(s-1))
      (𝓝[Ioi (1:ℝ)] 1)
      (𝓝 (Real.exp (Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral W X))) := by
  let L := sourceLift W g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) L
  have hSame (t : ℝ) : actualOrientedOrbitalHeatReal L.group t =
      (actualWpFullHeatOrbital W X (t:ℂ)).re := by
    simp only [actualOrientedOrbitalHeatReal,actualWpFullHeatOrbital,dite_eq_left hs,L]
  have hSmall : IntegrableOn (fun t : ℝ => actualOrientedOrbitalHeatReal L.group t/t) (Ioo 0 1) := by
    simpa only [hSame] using actual_wp_orbital_heat_fixed_small_integrable W hs X
  have hLarge : IntegrableOn (fun t : ℝ => (actualOrientedOrbitalHeatReal L.group t-1)/t) (Ioi 1) := by
    simpa only [hSame] using actual_wp_orbital_heat_fixed_large_integrable W hGraph E hE hs X
  simpa only [orientedOrbitalHeatIntegral,actualWpOrbitalHeatIntegral,hSame] using
    actual_oriented_euler_right_derivative L.group hf hSmall hLarge

end WP.V5.Stage1.RegularizedHeat
