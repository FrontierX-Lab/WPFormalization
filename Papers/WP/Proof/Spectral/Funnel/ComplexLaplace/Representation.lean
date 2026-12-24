import Papers.WP.Proof.Spectral.Funnel.ComplexLaplace.Kernel
import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Source
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.MeasurePairing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! OWN complex extension of the ORIGINAL compact Riesz representation.
The real Laplace identities are already proved by actual cutoffs, then
analytic uniqueness gives the full complex half-plane, not an assumed law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ComplexLaplace
open MeasureTheory Set Complex Filter ModelZeta FunnelLaplace IntegratedAnalytic
open WP.V5.Spectral.PositiveOrbital WP.V5.Spectral.OrientedFunnel
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology CompactlySupported

lemma represented_transform_real (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (a : ℝ) (ha : 1 < a) : measureTransform mu (a : ℂ) = geometricA (a : ℂ) := by
  unfold measureTransform geometricA orbitalIntegrand
  simp_rw [kernel_real, ← real_laplace_orbital_complex, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, (represented_measure_laplace mu hmu a ha).2]

/-- The actual compact representation, rather than a desired Laplace law,
forces equality of the genuine complex transforms on the WHOLE half-plane. -/
theorem represented_measure_complex_laplace (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (z : ℂ) (hz : 1 < z.re) :
    Integrable (kernel z) mu ∧ measureTransform mu z = geometricA z := by
  have hm (a : ℝ) (ha : 1 < a) := (represented_measure_laplace mu hmu a ha).1
  refine ⟨measure_transform_integrable mu hm z hz, ?_⟩
  have hf := measure_transform_analytic mu hm
  have hp : IsPreconnected (rightHalfPlane 1) :=
    (convex_halfSpace_re_gt (r := 1)).isPreconnected
  have hb : (2 : ℂ) ∈ rightHalfPlane 1 := by change (1 : ℝ) < 2; norm_num
  have hacc : (2 : ℂ) ∈ closure ({w | measureTransform mu w = geometricA w} \ {(2 : ℂ)}) := by
    let q : ℕ → ℂ := fun n => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have ht : Tendsto q atTop (𝓝 (2 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa only [q, Function.comp_def, add_zero, Complex.ofReal_ofNat] using h
    apply mem_closure_of_tendsto ht (Eventually.of_forall ?_)
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨represented_transform_real mu hmu (2 + 1 / ((n : ℝ) + 1)) (by linarith), ?_⟩
    change q n ≠ 2
    intro he
    have hh := congrArg Complex.re he
    dsimp [q] at hh
    norm_num at hh
    linarith
  exact hf.eqOn_of_preconnected_of_mem_closure geometric_A_analytic hp hb hacc hz

/-- The original actual A(z) is the complex Laplace transform of the ONE
compactly represented actual measure; no new derivative/eta field is used. -/
theorem actual_A_eq_measure_transform (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) (z : ℂ) (hz : 1 < z.re) :
    Integrable (kernel z) mu ∧ actualA Z z = measureTransform mu z := by
  obtain ⟨hi, he⟩ := represented_measure_complex_laplace mu hmu z hz
  exact ⟨hi, (actual_A_eq_geometric Z hZ z hz).trans he.symm⟩

/-- Positivity of the ACTUAL representing measure gives the printed
vertical-line bound, without any vertical-strip growth premise. -/
theorem actual_A_vertical_bound (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) (z : ℂ) (hz : 1 < z.re) :
    ‖actualA Z z‖ ≤ (actualA Z (z.re : ℂ)).re := by
  rw [(actual_A_eq_measure_transform mu hmu Z hZ z hz).2,
    (actual_A_eq_measure_transform mu hmu Z hZ (z.re : ℂ) hz).2]
  unfold measureTransform
  calc
    _ ≤ ∫ u, ‖kernel z u‖ ∂mu := norm_integral_le_integral_norm _
    _ = ∫ u, realLaplace z.re u ∂mu := by simp_rw [kernel_norm]
    _ = (∫ u, kernel (z.re : ℂ) u ∂mu).re := by
      simp_rw [kernel_real]
      rw [integral_complex_ofReal, Complex.ofReal_re]

end WP.V5.Spectral.ComplexLaplace
