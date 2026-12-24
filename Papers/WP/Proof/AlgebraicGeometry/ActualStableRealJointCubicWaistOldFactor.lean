import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldVelocity

/-! Rescale the period by an arbitrary constant in the developed coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

local notation "Ω" => (2 * (π : ℂ) * Complex.I)
variable {L r R : ℝ} {U B : ℂ} {F q f G : ℂ → ℂ} {k : ℤ}


theorem waist_contour_factor {z : ℂ} (hL : 0 < L)
    (hR : ∀ s ∈ Icc (0 : ℝ) L, z + s ∈ ball (0 : ℂ) R)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (he : ∀ u ∈ ball (0 : ℂ) R, Complex.exp (G u) = f u - U)
    {Q : ℝ → ℂ} (hq : ∀ s ∈ Icc (0 : ℝ) L, Q s = q (f (z + s)) * deriv f (z + s) ^ 2)
    {C : ℂ}
    (hi : IntervalIntegrable
      (fun s : ℝ => (f (z + s) - U) * q (f (z + s)) * deriv f (z + s)) volume 0 L ∧
      (∫ s in (0 : ℝ)..L, (f (z + s) - U) * q (f (z + s)) * deriv f (z + s)) = C) (a : ℂ) :
    IntervalIntegrable (fun s : ℝ => a / deriv G (z + s) * Q s) volume 0 L ∧
      (∫ s in (0 : ℝ)..L, a / deriv G (z + s) * Q s) = a * C := by
  have hv : EqOn
      (fun s : ℝ => a * ((f (z + s) - U) * q (f (z + s)) * deriv f (z + s)))
      (fun s : ℝ => a / deriv G (z + s) * Q s) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    intro s hs
    have ht := hR s hs
    change a * ((f (z + s) - U) * q (f (z + s)) * deriv f (z + s)) = a / deriv G (z + s) * Q s
    rw [hq s hs,(waist_velocity hG he ht).deriv]
    by_cases hn : deriv G (z + s) = 0
    · simp [hn]
    field_simp
  refine ⟨(hi.1.const_mul a).congr (hv.mono uIoc_subset_uIcc),?_⟩
  rw [← intervalIntegral.integral_congr hv,intervalIntegral.integral_const_mul,hi.2]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
