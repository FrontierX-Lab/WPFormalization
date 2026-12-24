import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiParameter
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The area mean of a holomorphic germ recovers its central value. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric Real
open scoped ENNReal Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Beltrami

private theorem angular (f : ℂ → ℂ) {r : ℝ} (h : DifferentiableOn ℂ f (closedBall 0 r))
    {t : ℝ} (ht : t ∈ Ioo 0 r) :
    (∫ u in Ioo (-π) π, f (Complex.polarCoord.symm (t, u))) = ∫ _u in Ioo (-π) π, f 0 := by
  have hs : closure (ball (0 : ℂ) |t|) ⊆ closedBall 0 r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      rw [abs_of_pos ht.1]
      exact ht.2.le))
  have ha := (h.mono hs).diffContOnCl.circleAverage
  have hb := Real.circleAverage_const (f 0) 0 t
  have he := ha.trans hb.symm
  rw [circleAverage_eq_integral_add (-π), circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 t θ)),
    intervalIntegral.integral_comp_add_right (fun _ => f 0), zero_add,
    show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at he
  apply (smul_right_injective ℂ (by positivity : (2 * π)⁻¹ ≠ (0 : ℝ)))
  simpa only [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_ofReal_mul_I] using he

private theorem polar_area (f : ℂ → ℂ) {r : ℝ} (h : ContinuousOn f (closedBall 0 r)) :
    (∫ z in ball 0 r, f z) =
      ∫ t in Ioo 0 r, t • ∫ u in Ioo (-π) π, f (Complex.polarCoord.symm (t, u)) := by
  let S := Ioo 0 r ×ˢ Ioo (-π) π
  let g := fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)
  have he : (∫ z in ball 0 r, f z) = ∫ p in S, g p := by
    rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
    rw [← inter_eq_right.mpr (show S ⊆ polarCoord.target from
      prod_mono Ioo_subset_Ioi_self Subset.rfl), ← setIntegral_indicator
        (show MeasurableSet S from measurableSet_Ioo.prod measurableSet_Ioo)]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    have ht : 0 < p.1 := hp.1
    have hi : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ S := by
      simp only [S, mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos ht,
        mem_prod, mem_Ioo, ht, true_and]
      exact ⟨fun h₁ => ⟨h₁, hp.2⟩, fun h₁ => h₁.1⟩
    simp only [indicator, hi, g]
    split <;> simp
  have hc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    simp_rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) *
        ((Real.cos p.2 : ℂ) + Real.sin p.2 * Complex.I)) from funext Complex.polarCoord_symm_apply]
    fun_prop
  have hi : IntegrableOn g S ((volume : Measure ℝ).prod volume) := by
    refine IntegrableOn.mono_set ?_ (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine continuous_fst.continuousOn.smul (h.comp hc.continuousOn ?_)
    intro p hp
    rw [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
    exact hp.1.2
  refine he.trans ((setIntegral_prod g hi).trans ?_)
  simp only [g, integral_smul]

theorem area_mean (f : ℂ → ℂ) {r : ℝ} (h : DifferentiableOn ℂ f (closedBall 0 r)) :
    (∫ z in ball 0 r, f z) = volume.real (ball (0 : ℂ) r) • f 0 := by
  rw [← setIntegral_const, polar_area f h.continuousOn, polar_area _ continuousOn_const]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => congrArg (t • ·) (angular f h ht)

end WP.Analysis.PlanarRegularity.Beltrami
