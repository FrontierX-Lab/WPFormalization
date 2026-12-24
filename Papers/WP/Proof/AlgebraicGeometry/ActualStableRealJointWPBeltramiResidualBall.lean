import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidual

/-! Local bounds and square-integrable derivatives away from infinity. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {H : ℂ → ℂ} {u : ↥𝔻₀ ≃ₜ ↥𝔻₀}
    (hu : ∀ z : ↥𝔻₀, H z.val = (u z).val) (h₀ : H 0 = 0)

def cutBall (R : ℝ) : Set ℂ := closedBall 0 R ∩ {z | ‖z‖ ≠ 1}

theorem cut_measurable (R : ℝ) : MeasurableSet (cutBall R) :=
  measurableSet_closedBall.inter (isOpen_ne_fun continuous_norm continuous_const).measurableSet

theorem cut_restrict (R : ℝ) :
    volume.restrict (closedBall (0 : ℂ) R) = volume.restrict (cutBall R) := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_norm_ne 1] with z hz
  exact propext ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩

private theorem cut_finite (R : ℝ) : IsFiniteMeasure (volume.restrict (cutBall R)) := by
  rw [← cut_restrict]
  exact isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

variable (h : ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z)
include hu h₀ h

theorem residual_locally : LocallyIntegrable (residual H) volume := by
  intro x
  let R := ‖x‖ + 2
  have hR : 1 < R := by dsimp [R]; linarith [norm_nonneg x]
  refine ⟨closedBall 0 R, closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr
    (by dsimp [R]; linarith)), ?_⟩
  rw [IntegrableOn, cut_restrict]
  have := cut_finite R
  have hc : ContinuousOn (residual H) (cutBall R) := fun z hz =>
    (residual_smooth hu h₀ h z hz.2).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := double_bound hu h₀ hR
  apply (integrable_const (‖scale H‖ * C + R)).mono'
    (hc.aestronglyMeasurable (cut_measurable R))
  filter_upwards [ae_restrict_mem (cut_measurable R)] with z hz
  have hb := mem_closedBall_zero_iff.mp hz.1
  exact residual_bound hb (hC z hb hz.2)

theorem residual_inner {μ : Coeff} (hn : ‖μ‖ < 1 / 2)
    (he : ∀ᵐ z, z ∈ 𝔻₀ → dbar H z = μ z * dz H z) {R : ℝ} (hR : 1 < R) :
    MemLp (dz (residual H)) 2 (volume.restrict (closedBall 0 R)) ∧
    MemLp (dbar (residual H)) 2 (volume.restrict (closedBall 0 R)) := by
  rw [cut_restrict]
  have := cut_finite R
  obtain ⟨C, hC⟩ := double_bound hu h₀ hR
  have hb : Bornology.IsBounded (double H '' cutBall R) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hC z (mem_closedBall_zero_iff.mp hz.1) hz.2
  obtain ⟨hp, hq⟩ := area_energy (cut_measurable R)
    (fun z hz => double_smooth hu h₀ h z hz.2) ((double_inj hu h₀).mono inter_subset_right)
    hb ((reflect_contract μ).trans_lt hn) (double_equation hu h₀ h he)
  constructor
  · apply MemLp.ae_eq _ ((hp.const_mul (scale H)).sub (memLp_const (2 : ℂ)))
    filter_upwards [ae_restrict_mem (cut_measurable R)] with z hz
    exact (residual_derivative ((double_smooth hu h₀ h z hz.2).differentiableAt
      one_ne_zero)).1.symm
  apply MemLp.ae_eq _ (hq.const_mul (scale H))
  filter_upwards [ae_restrict_mem (cut_measurable R)] with z hz
  exact (residual_derivative ((double_smooth hu h₀ h z hz.2).differentiableAt
    one_ne_zero)).2.symm

end WP.Analysis.PlanarRegularity.Beltrami
