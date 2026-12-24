import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLogControl

/-! Measurability on the punctured disk and the limiting logarithmic correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r

theorem disk_ae (r : ℝ) : ∀ᵐ z ∂volume.restrict (D r), z ∈ D r ∧ z ≠ 0 := by
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (0 : ℂ))
  exact (ae_restrict_mem measurableSet_closedBall).and (ae_restrict_of_ae hn)

theorem disk_measurable {F : Type} [NormedAddCommGroup F] {φ : ℂ → F}
    (h : ∀ z ∈ D r, z ≠ 0 → ContinuousAt φ z) :
    AEStronglyMeasurable φ (volume.restrict (D r)) := by
  have he : D r =ᵐ[volume] (D r \ {0}) := by
    have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (0 : ℂ))
    filter_upwards [hn] with z hz
    exact propext ⟨fun ht => ⟨ht, hz⟩, fun ht => ht.1⟩
  rw [Measure.restrict_congr_set he]
  have hc : ContinuousOn φ (D r \ {0}) :=
    fun z hz => (h z hz.1 hz.2).continuousWithinAt
  exact hc.aestronglyMeasurable (measurableSet_closedBall.diff (measurableSet_singleton _))

open Boundary

theorem log_control_limit (h : CompleteCusp f 0) :
    Tendsto (fun z => logControl f z - 2 * Real.log (Real.log ‖z‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 + Real.log 2)) := by
  have hh := cusp_correction h
  have he := tendsto_const_nhds (x := (1 : ℝ) + Real.log 2) |>.sub hh
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < Real.log 2 from
    Real.log_pos (by norm_num))), (CuspCoordinate.shift_limit (0 : ℂ)).eventually
    (eventually_lt_atBot (-1))] with z hz ht
  rw [sub_zero] at ht
  have hn : 0 ≤ Real.log (Real.log ‖z‖) := by
    rw [← Real.log_neg_eq_log]
    exact Real.log_nonneg (by linarith)
  simp only [cuspModel, sub_zero] at hz ⊢
  have ha : 0 ≤ -f z - 2 * Real.log ‖z‖ := by linarith
  rw [logControl, Real.norm_of_nonneg ha]
  ring

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
