import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinKernel

/-! Recover the integral on a compact disc by shrinking the inner radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

variable {f : ℂ → ℂ} {R : ℝ}

theorem spin_hole (hi : Integrable f) (ho : ∀ z, R ≤ ‖z‖ → f z = 0) :
    Tendsto (fun r : ℝ => ∫ z in {z | ‖z‖ ∈ Ioo r R}, f z)
      (𝓝[>] 0) (𝓝 (∫ z, f z)) := by
  have hs (r : ℝ) : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioo r R} :=
    measurableSet_Ioo.preimage measurable_norm
  simp_rw [← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    (Eventually.of_forall fun r => (hi.indicator (hs r)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      norm_indicator_le_norm_self _ _) hi.norm ?_
  filter_upwards [no_origin] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hz))] with r hr
  by_cases he : ‖z‖ < R
  · exact (indicator_of_mem (show z ∈ {z : ℂ | ‖z‖ ∈ Ioo r R} from ⟨hr,he⟩) f).symm
  rw [indicator_of_notMem (show z ∉ {z : ℂ | ‖z‖ ∈ Ioo r R} from fun h => he h.2),
    ho z (le_of_not_gt he)]

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
