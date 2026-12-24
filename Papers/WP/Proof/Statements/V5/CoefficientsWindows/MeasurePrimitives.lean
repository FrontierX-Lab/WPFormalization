import Papers.WP.Proof.Coefficients.V5PositiveRiesz.Representation
import Papers.WP.Proof.Coefficients.V5SignedRiesz
import Mathlib

/-! Classical measure-theoretic statements, separated from their unconstructed
spectral applications. A signed integral is defined using the actual Jordan
decomposition of a genuine SignedMeasure; it is not a supplied trace function.
Theorems admitted here are Task2 declarations only. -/
set_option autoImplicit false
noncomputable section
universe u
namespace WP.Task2.CoefficientsWindows
open MeasureTheory CompactlySupportedContinuousMap Set Filter
open scoped Topology ENNReal

-- Proposed ID: v5:ext:riesz-representation, positive component.
theorem positive_riesz_representation {X : Type u}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ) :
    ∃! μ : Measure X, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
      ∀ f : CompactlySupportedContinuousMap X ℝ, (∫ x, f x ∂μ)=Λ f := by
  exact WP.V5.Stage1.PositiveRiesz.positive_riesz_representation_proved Λ

-- Proposed ID: v5:ext:riesz-representation, signed component.
theorem signed_riesz_representation {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : C(X,ℝ) →L[ℝ] ℝ) :
    ∃! μ : SignedMeasure X, μ.totalVariation.Regular ∧
      ∀ f : C(X,ℝ), signedJordanIntegral μ f=Λ f := by
  exact signed_riesz_representation_proved Λ

-- Proposed ID: v5:ext:portmanteau.
/-- Weak convergence of finite measures; this is not a theorem about a vague
locally finite spectral measure until the needed localization is supplied. -/
theorem finite_measure_open_portmanteau {X : Type u}
    [MeasurableSpace X] [TopologicalSpace X] [HasOuterApproxClosed X]
    [OpensMeasurableSpace X] (μs : ℕ → FiniteMeasure X) (μ : FiniteMeasure X)
    (hμ : Tendsto μs atTop (𝓝 μ)) (U : Set X) (hU : IsOpen U) :
    (μ : Measure X) U ≤ atTop.liminf (fun n => (μs n : Measure X) U) := by
  have hmass : Tendsto (fun n => (μs n : Measure X) univ) atTop (𝓝 ((μ : Measure X) univ)) := by
    have key := (ENNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
    change Tendsto (fun n => ((μs n).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) at key
    simpa only [FiniteMeasure.ennreal_mass] using key
  have hcomp : atTop.limsup (fun n => (μs n : Measure X) Uᶜ) ≤ (μ : Measure X) Uᶜ :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ hU.isClosed_compl
  apply le_of_forall_lt
  intro c hc
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hstrict : c' + (μ : Measure X) Uᶜ < (μ : Measure X) univ := by
    rw [← measure_add_measure_compl hU.measurableSet]
    exact (ENNReal.add_lt_add_iff_right (measure_ne_top _ _)).mpr hc'
  obtain ⟨d, hd, hdμ⟩ := exists_between hstrict
  have hcomp' : atTop.limsup (fun n => c' + (μs n : Measure X) Uᶜ) < d := by
    rw [limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact (add_le_add le_rfl hcomp).trans_lt hd
  have heMass : ∀ᶠ n in atTop, d < (μs n : Measure X) univ :=
    hmass.eventually (Ioi_mem_nhds hdμ)
  have he : ∀ᶠ n in atTop, c' ≤ (μs n : Measure X) U := by
    filter_upwards [eventually_lt_of_limsup_lt hcomp', heMass] with n hcn hdn
    refine le_of_not_gt fun hn => ?_
    have hsum : (μs n : Measure X) U + (μs n : Measure X) Uᶜ = (μs n : Measure X) univ :=
      measure_add_measure_compl hU.measurableSet
    exact (not_lt_of_ge (add_le_add (le_of_lt hn) le_rfl)) (hcn.trans (hdn.trans_eq hsum.symm))
  exact hcc'.trans_le (le_liminf_of_le (by isBoundedDefault) he)

end WP.Task2.CoefficientsWindows
