import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDiskMeasure

/-! Integrability of one joint majorant for all orders of differentiation. -/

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

open Boundary

theorem area_control_limit (h : CompleteCusp f 0) :
    Tendsto (fun z => radialScale z * areaControl f z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2)) := by
  have h₁ := radial_zero.1.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  rw [radial_zero.2] at h₁
  have hh := h₁.add (scaled_area h)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with z
  rw [areaControl, mul_add, mul_one]

theorem joint_integrable (hr : 0 < r) (h : CompleteDisk r f) :
    ∃ R : ℝ, 0 < R ∧ R ≤ r ∧ IntegrableOn (logControl f * areaControl f) (D R) := by
  let B := ‖1 + Real.log 2‖ + 1
  let A := ‖(1 : ℝ) / 2‖ + 1
  have h₁ := (log_control_limit h.1).norm.eventually (Iio_mem_nhds (show ‖1 + Real.log 2‖ < B
    from lt_add_one _))
  have h₂ := (area_control_limit h.1).norm.eventually (Iio_mem_nhds (show ‖(1 : ℝ) / 2‖ < A
    from lt_add_one _))
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      ‖(logControl f * areaControl f) z‖ ≤ A * radialCap B z := by
    apply (eventually_nhdsWithin_iff (s := ({0} : Set ℂ)ᶜ)).mp
    filter_upwards [h₁, h₂, self_mem_nhdsWithin,
      (CuspCoordinate.shift_limit (0 : ℂ)).eventually (eventually_lt_atBot 0)]
      with z hz hz' hw hl
    rw [Pi.mul_apply, mul_comm (logControl f z)]
    rw [sub_zero] at hl
    exact radial_bound hw hl (le_of_lt hz) (le_of_lt hz')
  obtain ⟨R, hR, h'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hn.and
    (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-1))))
  have hs : D(min r R) ⊆ D R := closedBall_subset_closedBall (min_le_right _ _)
  have ht : D(min r R) ⊆ D r := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨min r R, lt_min hr hR, min_le_left _ _, ?_⟩
  have hi := (radial_integrable B).mono_set (s := D(min r R)) (fun _ hz => (h' (hs hz)).2)
  refine (hi.const_mul A).mono' (disk_measurable ?_) ?_
  · intro z hz hz'
    have hf := (h.2 z (ht hz) hz').1.continuousAt
    exact (continuousAt_const.add
      (hf.neg.sub (continuousAt_const.mul (continuousAt_id.norm.log
        (norm_ne_zero_iff.mpr hz')))).norm).mul (continuousAt_const.add hf.rexp)
  exact (disk_ae _).mono fun _ hz => (h' (hs hz.1)).1 hz.2

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
