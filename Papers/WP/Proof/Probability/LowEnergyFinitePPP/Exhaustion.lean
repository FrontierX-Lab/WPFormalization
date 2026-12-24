import Papers.WP.Proof.Critical.ModelEnergyGap.GapVoid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-! Explicit compact-prefix exhaustion of the SAME LowEnergy=[0,1/4).
No energy chart, PPP result or external mathematical input is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.EnergyFinitePPP
open Set Filter MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal

def cutoff (n : ℕ) : ℝ := 1/4-1/((n+5:ℕ):ℝ)

theorem cutoff_lt_quarter (n : ℕ) : cutoff n<1/4 := by
  apply sub_lt_self
  exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))

theorem cutoff_monotone : Monotone cutoff := by
  intro n m hnm
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.add_le_add_right hnm 5)

theorem cutoff_tendsto : Tendsto cutoff atTop (𝓝 (1/4:ℝ)) := by
  have hi : Tendsto (fun n : ℕ => 1/((n+5:ℕ):ℝ)) atTop (𝓝 (0:ℝ)) :=
    (tendsto_add_atTop_iff_nat 5).mpr tendsto_one_div_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ => 1/4-1/((n+5:ℕ):ℝ)) atTop (𝓝 (1/4:ℝ))
  simpa only [sub_zero] using (tendsto_const_nhds.sub hi)

def compactPrefix (n : ℕ) : RelCompactBorelWindow ActualOperator.LowEnergy :=
  ModelGap.lowPrefixWindow (cutoff n) (cutoff_lt_quarter n)

def truncateWindow (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) (n : ℕ) :
    RelCompactBorelWindow ActualOperator.LowEnergy where
  carrier := B ∩ (compactPrefix n).carrier
  measurableSet := hB.inter (compactPrefix n).measurableSet
  compactClosure := (compactPrefix n).compactClosure.of_isClosed_subset
    isClosed_closure (closure_mono inter_subset_right)

theorem truncateWindow_monotone (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) :
    Monotone (fun n => (truncateWindow B hB n).carrier) := by
  intro n m hnm e he
  exact ⟨he.1,he.2.trans (cutoff_monotone hnm)⟩

theorem truncateWindow_iUnion (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) :
    (⋃n : ℕ,(truncateWindow B hB n).carrier)=B := by
  ext e
  constructor
  · intro he
    obtain ⟨n,hn⟩ := mem_iUnion.mp he
    exact hn.1
  · intro he
    obtain ⟨n,hn⟩ := (cutoff_tendsto.eventually (lt_mem_nhds e.property.2)).exists
    exact mem_iUnion.mpr ⟨n,he,hn.le⟩

theorem truncateWindow_measure_tendsto (μ : Measure ActualOperator.LowEnergy)
    (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) :
    Tendsto (fun n => μ (truncateWindow B hB n).carrier) atTop (𝓝 (μ B)) := by
  have h := tendsto_measure_iUnion_atTop (μ:=μ) (truncateWindow_monotone B hB)
  exact (congrArg μ (truncateWindow_iUnion B hB)) ▸ h

end WP.V5.Stage1.EnergyFinitePPP
