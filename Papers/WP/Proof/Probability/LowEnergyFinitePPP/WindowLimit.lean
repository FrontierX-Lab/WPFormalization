import Papers.WP.Proof.Probability.LowEnergyFinitePPP.Exhaustion
import Papers.WP.Proof.Probability.V5PointMeasureStatements
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Finite-intensity Borel windows are exhausted by actual compact-prefix
windows. Random counts retain their ENNReal values, including infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.EnergyFinitePPP
open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal NNReal

def countCast {d : ℕ} (k : Fin d→ℕ) : Fin d→ℝ≥0∞ := fun i => (k i:ℝ≥0∞)

theorem countCast_continuous {d : ℕ} : Continuous (@countCast d) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n:ℝ≥0∞))).comp
    (continuous_apply i)

def truncatedWindows {d : ℕ} {ν : Measure ActualOperator.LowEnergy}
    (B : Fin d→FiniteIntensityBorelWindow ActualOperator.LowEnergy ν) (n : ℕ) :
    Fin d→RelCompactBorelWindow ActualOperator.LowEnergy :=
  fun i => truncateWindow (B i).carrier (B i).measurableSet n

theorem truncatedWindows_disjoint {d : ℕ} {ν : Measure ActualOperator.LowEnergy}
    (B : Fin d→FiniteIntensityBorelWindow ActualOperator.LowEnergy ν)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier)) (n : ℕ) :
    DisjointWindows ActualOperator.LowEnergy (truncatedWindows B n) := by
  intro i j hij
  exact (hB hij).mono inter_subset_left inter_subset_left

theorem truncatedRates_tendsto {d : ℕ} (ν : Measure ActualOperator.LowEnergy)
    [IsFiniteMeasureOnCompacts ν]
    (B : Fin d→FiniteIntensityBorelWindow ActualOperator.LowEnergy ν) (i : Fin d) :
    Tendsto (fun n => windowRates ActualOperator.LowEnergy ν (truncatedWindows B n) i)
      atTop (𝓝 ((ν (B i).carrier).toNNReal)) := by
  exact (ENNReal.tendsto_toNNReal (B i).finiteIntensity.ne).comp
    (truncateWindow_measure_tendsto ν (B i).carrier (B i).measurableSet)

theorem truncatedCounts_tendsto {d : ℕ} {ν : Measure ActualOperator.LowEnergy}
    (B : Fin d→FiniteIntensityBorelWindow ActualOperator.LowEnergy ν)
    (ξ : PointMeasure ActualOperator.LowEnergy) :
    Tendsto (fun n => countCast (windowCountVector ActualOperator.LowEnergy
        (truncatedWindows B n) ξ)) atTop
      (𝓝 (fun i => ξ.toMeasure (B i).carrier)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (truncateWindow_measure_tendsto ξ.toMeasure (B i).carrier (B i).measurableSet).congr'
    (Eventually.of_forall (fun n => ξ.count_spec ActualOperator.LowEnergy
      (truncatedWindows B n i)))

theorem finiteWindowCounts_aemeasurable {d : ℕ} (ν : Measure ActualOperator.LowEnergy)
    [IsFiniteMeasureOnCompacts ν] (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hQ : IsPoissonPointProcessLaw ActualOperator.LowEnergy ν Q)
    (B : Fin d→FiniteIntensityBorelWindow ActualOperator.LowEnergy ν)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier)) :
    AEMeasurable (fun ξ : PointMeasure ActualOperator.LowEnergy =>
      fun i => ξ.toMeasure (B i).carrier) (Q : Measure _) := by
  have hm (n : ℕ) : AEMeasurable (fun ξ => countCast
      (windowCountVector ActualOperator.LowEnergy (truncatedWindows B n) ξ)) (Q : Measure _) :=
    countCast_continuous.measurable.comp_aemeasurable
      (hQ d (truncatedWindows B n) (truncatedWindows_disjoint B hB n)).aemeasurable
  exact aemeasurable_of_tendsto_metrizable_ae' hm
    (Eventually.of_forall (truncatedCounts_tendsto B))

end WP.V5.Stage1.EnergyFinitePPP
