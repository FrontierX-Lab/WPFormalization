import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPhysicalMass

/-! Dilation of the physical McShane kernels and the two length integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

theorem ray_dilate (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ t, f t ∂ray) = r * ∫ t, f (r * t) ∂ray := by
  unfold ray
  rw [integral_comp_mul_left_Ioi f _ hr, mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']

theorem gap_log (r : ℝ) (hr : 0 < r) (x t : ℝ) :
    fourMarkedGapLogarithm (r * x) (r * t) = r / 2 * soft r (x - t) := by
  rw [fourMarkedGapLogarithm, soft, show (r * x - r * t) / 2 = r / 2 * (x - t) by ring]
  field_simp

theorem physical_kernel (r : ℝ) (hr : 0 < r) (x y t : ℝ) :
    fourMarkedBoundaryGap (r * x) (r * y) (r * t) =
      r / 2 * (kernel r (x + y) t + kernel r (x - y) t) := by
  rw [fourMarkedBoundaryGap_eq_gapLogarithms,
    show -(r * x) + r * y = r * -(x - y) by ring,
    show -(r * x) - r * y = r * -(x + y) by ring,
    ← mul_add, ← mul_sub, gap_log r hr, gap_log r hr, gap_log r hr, gap_log r hr]
  unfold kernel
  ring

def rawInterior (x : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ t, ∫ s, fourMarkedBoundaryGap x 0 (t + s) * f t s ∂ray ∂ray

theorem interior_dilate (r : ℝ) (hr : 0 < r) (x b : ℝ) (f w : ℝ → ℝ → ℝ)
    (h : ∀ t s, f (r * t) (r * s) = b * w t s) :
    rawInterior (r * x) f = r ^ 3 * b * interior r x w := by
  have he (t : ℝ) :
      (∫ s, fourMarkedBoundaryGap (r * x) 0 (r * t + s) * f (r * t) s ∂ray) =
        r ^ 2 * b * ∫ s, kernel r x (t + s) * w t s ∂ray := by
    rw [ray_dilate r hr, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with s
    rw [← mul_add, h, show fourMarkedBoundaryGap (r * x) 0 (r * (t + s)) =
        r / 2 * (kernel r x (t + s) + kernel r x (t + s)) by
      simpa using physical_kernel r hr x 0 (t + s)]
    ring
  rw [rawInterior, ray_dilate r hr]
  simp only [he, integral_const_mul, interior]
  ring

theorem flow_integrable (h : PhysicalApproximation) (g : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (q : ℝ) (L : List ℝ) (hp : ∀ t ∈ L, 0 ≤ t) :
    Integrable (fun t => kernel r q t * sheet g r (t :: L)) ray := by
  obtain ⟨B, hB, hf⟩ := control_one h g L hp
  refine (hB.const_mul (exp q + exp (-q))).mono' ?_ ?_
  · have hm : Measurable (kernel r q) := by unfold kernel soft; fun_prop
    exact hm.aestronglyMeasurable.mul (hf r hr).1
  filter_upwards [(hf r hr).2] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (kernel_bound hr q _) (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
