import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenModelTailTotal

/-! At real initial spectral arguments the analytic complete-model
correction is the inclusion of its physical real diagonal integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

private theorem free_hyperbolic_resolvent_kernel_initial_ofReal
    (r : ℝ) (hr : 1 < r) (u : ℝ) (hu : 0 < u) :
    Complex.ofReal (freeHyperbolicResolventKernel (r : ℂ) u).re =
      freeHyperbolicResolventKernel (r : ℂ) u := by
  let d := Real.arcosh (1 + u/2)
  have hd : 0 < d := Real.arcosh_pos (by linarith)
  have he : 2 * (Real.cosh d - 1) = u := by
    dsimp only [d]
    rw [Real.cosh_arcosh (by linarith)]
    ring
  have hEq : freeHyperbolicGreenProfile (r : ℂ) d = freeHyperbolicResolventKernel (r : ℂ) u := by
    change freeHyperbolicResolventKernel (r : ℂ) (2 * (Real.cosh d - 1)) = _
    rw [he]
  rw [← hEq]
  exact Complex.ext (Complex.ofReal_re _) (by
    rw [Complex.ofReal_im,original_free_green_profile_im_eq_zero r d hr hd])

/-- The weighted complex tail lies on the real line at any actual real
initial point, with the same integration and complete repetition count. -/
theorem physical_cyclic_green_tail_initial_ofReal (ell : ℝ≥0) (A : ℝ) (hA : 0 < A)
    (W : ℝ → ℝ) (r : ℝ) (hr : 1 < r) :
    Complex.ofReal (physicalCyclicGreenTail ell A W (r : ℂ)).re =
      physicalCyclicGreenTail ell A W (r : ℂ) := by
  let N := {n : ℤ // n ≠ 0}
  let G (a : ℝ) (n : N) :=
    freeHyperbolicResolventKernel (r : ℂ) (pinchingCylinderDiagonalDisplacement ell a n.val)
  let F (a : ℝ) := (W a : ℂ) * ∑' n : N,G a n
  have hTerm (a : ℝ) (ha : a ∈ Ioi A) (n : N) : Complex.ofReal (G a n).re = G a n := by
    have ha₀ : 0 < a := hA.trans ha
    have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.property
    exact free_hyperbolic_resolvent_kernel_initial_ofReal r hr _
      ((sq_pos_of_ne_zero (mul_ne_zero ha₀.ne' hn)).trans_le
        (pinchingCylinderDiagonalDisplacement_lower ell a n.val ell.property))
  have hF (a : ℝ) (ha : a ∈ Ioi A) :
      F a = Complex.ofReal (W a * ∑' n : N,(G a n).re) := by
    rw [Complex.ofReal_mul,Complex.ofReal_tsum]
    dsimp only [F]
    congr 1
    exact tsum_congr fun n => (hTerm a ha n).symm
  have hVal : physicalCyclicGreenTail ell A W (r : ℂ) =
      Complex.ofReal (∫ a in Ioi A,W a * ∑' n : N,(G a n).re) := by
    change (∫ a in Ioi A,F a) = _
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi hF
  rw [hVal,Complex.ofReal_re]

/-- The positive or endpoint total model correction has the same
complex value as its real initial trace normalization. -/
theorem physical_total_cyclic_green_tail_initial_ofReal (ell : ℝ≥0) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ) (r : ℝ) (hr : 1 < r) :
    Complex.ofReal (physicalTotalCyclicGreenTail ell A B W V (r : ℂ)).re =
      physicalTotalCyclicGreenTail ell A B W V (r : ℂ) := by
  unfold physicalTotalCyclicGreenTail
  rw [Complex.add_re,Complex.mul_re]
  norm_num
  rw [physical_cyclic_green_tail_initial_ofReal ell A hA W r hr,
    physical_cyclic_green_tail_initial_ofReal 0 B hB V r hr]

/-- The signed real model complement at two initial arguments enters the
actual holomorphic trace without leaving an extra real-part operation. -/
theorem physical_total_cyclic_green_initial_difference_ofReal (ell : ℝ≥0) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    Complex.ofReal (physicalTotalCyclicGreenTail ell A B W V (r : ℂ) -
      physicalTotalCyclicGreenTail ell A B W V (w : ℂ)).re =
      physicalTotalCyclicGreenTail ell A B W V (r : ℂ) -
        physicalTotalCyclicGreenTail ell A B W V (w : ℂ) := by
  rw [Complex.sub_re,Complex.ofReal_sub,
    physical_total_cyclic_green_tail_initial_ofReal ell A B hA hB W V r hr,
    physical_total_cyclic_green_tail_initial_ofReal ell A B hA hB W V w hw]

end WP.V5.Spectral.SchulzeExact
