import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows
import Papers.WP.Proof.Local.SamplingCounting.Global

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

/-- Literal simple atomic count, with no measurable enumeration of atoms. -/
theorem configuration_count_eq_restrict (q : Configuration PSL2) :
    q.countingMeasure = Measure.count.restrict (q.atoms : Set PSL2) := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs]
  have he : s ∩ (q.atoms : Set PSL2) = ((q.atoms.filter fun a => a ∈ s) : Set PSL2) := by
    ext a;simp [and_comm]
  rw [he,Measure.count_apply_finset]
  unfold Configuration.countingMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hs]
  simp only [Set.indicator_apply,Pi.one_apply]
  rw [←Finset.sum_filter]
  simp

theorem actual_window_count_eq_subgroup_restrict (Gamma : SurfaceGroup) (n : ℕ) :
    (actualFullWindow Gamma n).countingMeasure =
      (WP.V5.Local.SamplingCounting.subgroupCounting Gamma.val).restrict (window (n : ℝ)) := by
  rw [configuration_count_eq_restrict]
  have he : ((actualFullWindow Gamma n).atoms : Set PSL2) =
      (Gamma.val.group : Set PSL2) ∩ window (n : ℝ) := by
    ext a;exact mem_actualFullWindow Gamma n a
  rw [he]
  change _ = (Measure.count.restrict (Gamma.val.group : Set PSL2)).restrict (window (n : ℝ))
  rw [Measure.restrict_restrict (WP.V5.Local.BallBorel.isCompact_window (n : ℝ)).isClosed.measurableSet]
  rw [Set.inter_comm]

theorem measurable_actual_full_window (n : ℕ) :
    Measurable (fun Gamma : SurfaceGroup => actualFullWindow Gamma n) := by
  apply measurable_comap_iff.mpr
  have hcount : Measurable (fun Gamma : SurfaceGroup =>
      (WP.V5.Local.SamplingCounting.subgroupCounting Gamma.val).restrict (window (n : ℝ))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe
      (hs.inter (WP.V5.Local.BallBorel.isCompact_window (n : ℝ)).isClosed.measurableSet)).comp
        WP.V5.Local.SamplingCounting.measurable_subgroupCounting
  simpa only [Function.comp_def,actual_window_count_eq_subgroup_restrict] using hcount

def actualWindows (Gamma : SurfaceGroup) : ValidWindows :=
  ⟨actualFullWindow Gamma,actual_full_window_relations Gamma⟩

theorem measurable_actual_windows : Measurable actualWindows := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval measurable_actual_full_window

theorem reconstruct_actual_windows (Gamma : SurfaceGroup) :
    surfaceMap (actualWindows Gamma) = Gamma := actual_windows_reconstruct_surface Gamma

theorem surfaceMap_surjective : Function.Surjective surfaceMap :=
  fun Gamma => ⟨actualWindows Gamma,reconstruct_actual_windows Gamma⟩

end WP.V5.Local.WindowGroup
