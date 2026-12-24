import Papers.WP.Proof.Probability.LowEnergyFinitePPP.WindowLimit
import Papers.WP.Proof.Probability.PoissonCountContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Compactness.LocallyCompact

/-! Genuine extension from relatively compact-window PPP laws to ALL finite
intensity Borel windows on the original LowEnergy interval. Joint ENNReal
counts are kept literally; no broad unfinished PPP bridge is consumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.EnergyFinitePPP
open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal NNReal

theorem lowEnergy_poisson_allFinite (ν : Measure ActualOperator.LowEnergy)
    [IsFiniteMeasureOnCompacts ν] (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hQ : IsPoissonPointProcessLaw ActualOperator.LowEnergy ν Q) :
    IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy ν Q := by
  let _ : LocallyCompactSpace ActualOperator.LowEnergy :=
    (isLocallyClosed_Ico (a := (0 : ℝ)) (b := (1 / 4 : ℝ))).locallyCompactSpace
  exact (poissonPointProcessLaw_allFinite_iff_relCompact _ ν Q).mpr hQ

end WP.V5.Stage1.EnergyFinitePPP
