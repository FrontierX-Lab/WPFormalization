import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistIncrement

/-! The winding term is the horizontal average of the logarithmic derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

variable {L B : ℝ}
local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_zero_mean (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * r))) (k : ℤ)
    (hk : ∀ z ∈ ball (0 : ℂ) r, g (z + L) - g z = k * τ)
    (hz : z ∈ ball (0 : ℂ) r) :
    (∫ t in (0 : ℝ)..L, deriv g (z + t) - k * τ / L) = 0 := by
  have ha := fun t (ht : t ∈ uIcc 0 L) => waist_segment hr hL hs hz ht
  have hd (t : ℝ) (ht : t ∈ uIcc 0 L) :
      HasDerivAt (fun a : ℝ => g (z + a)) (deriv g (z + t)) t := by
    have hh := (hg.differentiableAt (isOpen_ball.mem_nhds (ha _ ht))).hasDerivAt.comp
      (t : ℂ) ((hasDerivAt_id' (t : ℂ)).const_add z)
    rw [mul_one] at hh
    exact hh.comp_ofReal
  have hi : ContinuousOn (fun t : ℝ => deriv g (z + t)) (uIcc 0 L) :=
    (hg.deriv isOpen_ball).continuousOn.comp
      (continuous_const.add Complex.continuous_ofReal).continuousOn ha
  rw [intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable,
    Complex.ofReal_zero,add_zero,hk z hz,intervalIntegral.integral_const,sub_zero,
    Complex.real_smul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne'),sub_self]

theorem waist_mean_bound (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * r))) (k : ℤ)
    (hk : ∀ z ∈ ball (0 : ℂ) r, g (z + L) - g z = k * τ)
    (hb : ∀ y ∈ ball (0 : ℂ) (2 * r), ‖deriv g y‖ ≤ B) :
    ‖(k : ℂ) * τ / L‖ ≤ B := by
  have hu := waist_zero_mean hr hL hs hg k hk (mem_ball_self hr)
  have ha := fun t (ht : t ∈ uIcc 0 L) => waist_segment hr hL hs (mem_ball_self hr) ht
  have hi : ContinuousOn (fun t : ℝ => deriv g ((0 : ℂ) + t)) (uIcc 0 L) :=
    (hg.deriv isOpen_ball).continuousOn.comp
      (continuous_const.add Complex.continuous_ofReal).continuousOn ha
  have hh (t : ℝ) (ht : t ∈ uIoc 0 L) : ‖deriv g ((0 : ℂ) + t)‖ ≤ B :=
    hb _ (ha _ (uIoc_subset_uIcc ht))
  have hh' := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
    sub_eq_zero,intervalIntegral.integral_const] at hu
  rw [hu,norm_smul,sub_zero,abs_of_pos hL,Real.norm_of_nonneg hL.le,mul_comm B] at hh'
  exact le_of_mul_le_mul_left hh' hL

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
