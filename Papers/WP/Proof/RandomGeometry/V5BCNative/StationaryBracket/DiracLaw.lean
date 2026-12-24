import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.ActualBracket
import Papers.WP.Proof.Probability.V5SpineClassical.ErgodicMean
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! True bracket law convergence, with the exact constant-Unit law required
by the approved generic Whitt type. No expected/bracket limit field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryBracket
open Common SpineKernel StationaryPath WP.Probability.SpineClassicalProposal

theorem actual_optional_bracket_inMeasure (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0≤t) :
    TendstoInMeasure stationaryRawLaw (fun n => scaledBracket (pathIncrement g) n t)
      atTop (fun _ : Trajectory => t*stationaryVariance g) := by
  let Y : Trajectory → ℝ := fun ω => (pathIncrement g 0 ω)^2
  have hmY : Measurable Y := ((measurable_chainIncrement g hg).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).pow_const 2
  have hiY : Integrable Y stationaryRawLaw :=
    (memLp_two_iff_integrable_sq (show AEStronglyMeasurable (pathIncrement g 0) stationaryRawLaw from
      ((measurable_chainIncrement g hg).comp
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).aestronglyMeasurable)).mp
      (actual_path_increment_memLp g hg hL2 0)
  have he (i : ℕ) (ω : Trajectory) : Y ((leftShift^[i]) ω) = (pathIncrement g i ω)^2 := by
    simp only [Y, pathIncrement, leftShift_iterate_eval, Nat.zero_add, Nat.one_add]
  have hI : (∫ ω, Y ω ∂stationaryRawLaw) = stationaryVariance g :=
    actual_path_square_integral g hg 0
  change TendstoInMeasure stationaryRawLaw
    (fun n ω => (∑ i ∈ Finset.range ⌊((n+1 : ℕ) : ℝ)*t⌋₊, (pathIncrement g i ω)^2) /
      ((n+1 : ℕ) : ℝ)) atTop _
  simpa only [birkhoffSum, he, hI] using
    WP.Probability.SpineClassical.scaled_birkhoffSum_tendstoInMeasure
      actual_stationary_raw_ergodic hmY hiY (fun _ => sq_nonneg _) t ht

theorem actual_optional_bracket_law (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0≤t) :
    WP.Probability.LawConverges (fun _ : ℕ => stationaryRawLaw)
      (fun n => scaledBracket (pathIncrement g) n t)
      (Measure.dirac ()) (fun _ : Unit => stationaryVariance g*t) := by
  have hBr := actual_optional_bracket_inMeasure g hg hL2 t ht
  have hD := hBr.tendstoInDistribution (fun n => (measurable_actual_bracket g hg n t).aemeasurable)
  have hL := (WP.Probability.lawConverges_iff_tendstoInDistribution
    (fun _ : ℕ => stationaryRawLaw) (fun n => scaledBracket (pathIncrement g) n t)
    stationaryRawLaw (fun _ : Trajectory => t*stationaryVariance g)
    (fun n => (measurable_actual_bracket g hg n t).aemeasurable) aemeasurable_const).mpr hD
  intro f
  simpa only [integral_const,probReal_univ,one_smul,integral_dirac,mul_comm] using hL f

end WP.V5.Brownian.BC.StationaryBracket
