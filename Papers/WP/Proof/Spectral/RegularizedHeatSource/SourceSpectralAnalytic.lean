import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralEnvelope
import Mathlib.Probability.Moments.ComplexMGF

/-! Holomorphy of the same actual signed-source heat, and its Borel
regularity at every complex time in the open right half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External ProbabilityTheory
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

theorem heat_analyticOnNhd_of_integrable (μ : Measure ℝ≥0)
    (hI : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ≥0 => Real.exp (-t * (x:ℝ))) μ) :
    AnalyticOnNhd ℂ (fun z => ∫ x : ℝ≥0, heatTest z x ∂μ) {z : ℂ | 0 < z.re} := by
  let f (x : ℝ≥0) : ℝ := -(x:ℝ)
  have hsub : Ioi (0:ℝ) ⊆ integrableExpSet f μ := by
    intro t ht
    change Integrable (fun x : ℝ≥0 => Real.exp (t*f x)) μ
    simpa only [f,mul_neg,neg_mul] using hI t ht
  have heq : (fun z => ∫ x : ℝ≥0, heatTest z x ∂μ) = complexMGF f μ := by
    funext z
    unfold complexMGF
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp only [f,heatTest,Complex.ofReal_neg,mul_neg,neg_mul])
  rw [heq]
  intro z hz
  have hint : z.re ∈ interior (integrableExpSet f μ) := by
    apply interior_mono hsub
    rw [isOpen_Ioi.interior_eq]
    exact hz
  exact analyticAt_complexMGF hint

/-- Both positive Radon representatives have genuine holomorphic Laplace
transforms. Their complex difference is the canonical regularized heat. -/
theorem actual_wp_regularized_heat_analyticOnNhd (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) :
    AnalyticOnNhd ℂ (actualWpRegularizedHeat W hGraph E hE X) {z : ℂ | 0 < z.re} := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hp (t : ℝ) (ht : 0 < t) : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x:ℝ))) μ.1.toMeasure := by
      have hI := actualNNReal_heat_integrable l.group C e hg he hf (t:ℂ)
        (by simpa only [Complex.ofReal_re] using ht)
      simpa only [real_heat_norm] using hI.1.norm
    have hn (t : ℝ) (ht : 0 < t) : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x:ℝ))) μ.2.toMeasure := by
      have hI := actualNNReal_heat_integrable l.group C e hg he hf (t:ℂ)
        (by simpa only [Complex.ofReal_re] using ht)
      simpa only [real_heat_norm] using hI.2.norm
    have hh : actualWpRegularizedHeat W hGraph E hE X =
        (fun z => (∫ x : ℝ≥0, heatTest z x ∂μ.1.toMeasure) -
          (∫ x : ℝ≥0, heatTest z x ∂μ.2.toMeasure)) := by
      funext z
      rw [actualWpRegularizedHeat,dite_eq_left hs]
      change (∫ x : ℝ≥0, heatTest z x ∂(actualPositiveEnergyMeasure l.group C e hg)) -
          (∫ x : ℝ≥0, heatTest z x ∂(actualNegativeEnergyMeasure l.group C e)) =
        (∫ x : ℝ≥0, heatTest z x ∂μ.1.toMeasure) - (∫ x : ℝ≥0, heatTest z x ∂μ.2.toMeasure)
      have hMeasures := actualNNRealPair_energy_measures l.group C e hg he hf
      simp only [μ, hMeasures.1, hMeasures.2]
    rw [hh]
    exact (heat_analyticOnNhd_of_integrable _ hp).sub (heat_analyticOnNhd_of_integrable _ hn)
  · have hh : actualWpRegularizedHeat W hGraph E hE X = (fun _ => 0) := by
      funext z
      rw [actualWpRegularizedHeat,dite_eq_right hs]
    rw [hh]
    exact analyticOnNhd_const

/-- At every eligible complex time the canonical signed spectral heat is
Borel on the original WP source, via its exact geometric identity. -/
theorem actual_wp_regularized_heat_measurable (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    {g n : ℕ} (z : ℂ) (hz : 0 < z.re) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpRegularizedHeat W hGraph E hE X z) := by
  by_cases hs : WP.Stable g n
  · simp_rw [actual_wp_regularized_heat_identity W hGraph E hE hs _ z hz]
    exact (actual_wp_full_heat_orbital_measurable W T AC z hz).const_add _
  · simpa only [actualWpRegularizedHeat,dite_eq_right hs] using
      (measurable_const (a:=(0:ℂ)) : Measurable (fun _ : G.Moduli g n (fun _ => 0) => (0:ℂ)))

end WP.V5.Stage1.RegularizedHeat
