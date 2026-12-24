import Papers.WP.Proof.RandomGeometry.V5BCNative.Doeblin.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualSpineProbabilities
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryInvariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.BadTransportNumeric
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselEndpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects
import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Analysis.RealBessel
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! Literal analytic definitions from the v5 Brownian appendix. They refer to the
project's actual Bessel series and actual first J0 zero. These definitions do not
construct the BC Markov chain, a WP surface, or a Brownian metric-measure law. -/
noncomputable section
namespace WP.V5.Brownian
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal

/- EXACT_ANALYTIC_OBJECTS_BLOCK_ONE_MOVED -/
/-- Blueprint v5:eq:bp-doeblin: actual formula minorization, without a fabricated chain. -/
theorem spine_doeblin : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ θ : SpineType,
      ENNReal.ofReal ε • stationaryTypeMeasure ≤ spineTransitionMeasure θ := by
  exact WP.V5.Brownian.Doeblin.spine_doeblin_proved

/-- Formula and stationarity obligations of v5:def:bp-spine-kernel.
This only states probability normalization, not a constructed stationary trajectory. -/
theorem spine_density_probabilities :
    IsProbabilityMeasure stationaryTypeMeasure ∧
      ∀ θ : SpineType, IsProbabilityMeasure (spineTransitionMeasure θ) := by
  exact StationaryAnalytic.spine_density_probabilities_proved

/-- The invariant probability-density identity, stated on every Borel set. -/
theorem stationary_density_invariant (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ θ in Ico 0 Real.pi,
      ENNReal.ofReal (stationaryTypeDensity θ) *
        ∫⁻ b in B ∩ Ico 0 Real.pi,
          ENNReal.ofReal (spineTransitionDensity θ b)) = stationaryTypeMeasure B := by
  exact StationaryAnalytic.stationary_density_invariant_proved B hB

/-- The uniform positive upper and lower bounds on the literal critical tree function. -/
theorem critical_function_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ θ ∈ Ico 0 Real.pi, c ≤ Fcrit θ ∧ Fcrit θ ≤ C := by
  exact AnalyticClosure.actual_critical_function_bounds

/-- Blueprint v5:ext:bp-bessel-input, with the literal real Bessel normalization. -/
theorem bessel_endpoint_inputs :
    (∀ t : ℝ, deriv J0 t = -J1 t) ∧
    deriv J0 WP.firstJ₀Zero ≠ 0 ∧
    (∀ t ∈ Ioo 0 WP.firstJ₀Zero, 0 < J0 t) ∧
    (∀ t ∈ Ioc 0 WP.firstJ₀Zero, 0 < J1 t) ∧
    Tendsto (fun t : ℝ => J1 t / t) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ θ ∈ Ico 0 Real.pi,
        c * (Real.pi - θ) ≤ H θ ∧ H θ ≤ C * (Real.pi - θ)) ∧
      (∀ b ∈ Ico 0 Real.pi,
        c * (Real.pi - b) ≤ |deriv H (Real.pi - b)| ∧
          |deriv H (Real.pi - b)| ≤ C * (Real.pi - b)) := by
  exact AnalyticClosure.actual_bessel_endpoint_inputs

/- EXACT_ANALYTIC_OBJECTS_BLOCK_TWO_MOVED -/
theorem bad_transport_numeric (R α ε : ℝ) (hR : 0 < R)
    (hα : 0 < α ∧ α < 1) (hε : 0 < ε) :
    (badTransportMass R α ε =O[atTop] (fun L : ℝ => Real.exp (-ε * L))) ∧
    Tendsto (badTransportMass R α ε) atTop (𝓝 0) := by
  exact AnalyticClosure.actual_bad_transport_numeric R α ε hR hα hε

end WP.V5.Brownian
