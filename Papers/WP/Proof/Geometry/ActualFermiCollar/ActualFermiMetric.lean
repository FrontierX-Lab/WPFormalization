import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates

/-! Literal Poincare tangent metric in the actual Fermi chart.
The four partial derivatives below refer to the actual upper-half-plane point.
-/

noncomputable section

open scoped UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar

def poincareTangentNormSq (z : ℍ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / z.im ^ 2

theorem fermiPoint_re_radial_derivative (r s : ℝ) :
    HasDerivAt (fun x => (fermiPoint x s).re)
      (Real.exp s / Real.cosh r ^ 2) r := by
  have hc : Real.cosh r ≠ 0 := ne_of_gt (Real.cosh_pos r)
  have hd := ((Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) hc).const_mul
    (Real.exp s)
  have hv : Real.exp s *
      ((Real.cosh r * Real.cosh r - Real.sinh r * Real.sinh r) / Real.cosh r ^ 2) =
      Real.exp s / Real.cosh r ^ 2 := by
    rw [show Real.cosh r * Real.cosh r - Real.sinh r * Real.sinh r = 1 by
      nlinarith [Real.cosh_sq_sub_sinh_sq r]]
    ring
  convert hd using 1
  · funext x
    dsimp [fermiPoint]
    ring
  · exact hv.symm

theorem fermiPoint_im_radial_derivative (r s : ℝ) :
    HasDerivAt (fun x => (fermiPoint x s).im)
      (-Real.exp s * Real.sinh r / Real.cosh r ^ 2) r := by
  have hd := (hasDerivAt_const r (Real.exp s)).div (Real.hasDerivAt_cosh r)
    (ne_of_gt (Real.cosh_pos r))
  change HasDerivAt ((fun _ : ℝ => Real.exp s) / Real.cosh)
    (-Real.exp s * Real.sinh r / Real.cosh r ^ 2) r
  simpa only [zero_mul, zero_sub, neg_mul] using hd

theorem fermiPoint_re_longitudinal_derivative (r s : ℝ) :
    HasDerivAt (fun x => (fermiPoint r x).re)
      (Real.exp s * Real.sinh r / Real.cosh r) s := by
  exact ((Real.hasDerivAt_exp s).mul_const (Real.sinh r)).div_const (Real.cosh r)

theorem fermiPoint_im_longitudinal_derivative (r s : ℝ) :
    HasDerivAt (fun x => (fermiPoint r x).im) (Real.exp s / Real.cosh r) s := by
  exact (Real.hasDerivAt_exp s).div_const (Real.cosh r)

/-- The velocity is the actual linear combination of the four chart partials. -/
def fermiVelocity (r s a b : ℝ) : ℝ × ℝ :=
  (a * (Real.exp s / Real.cosh r ^ 2) +
      b * (Real.exp s * Real.sinh r / Real.cosh r),
    a * (-Real.exp s * Real.sinh r / Real.cosh r ^ 2) +
      b * (Real.exp s / Real.cosh r))

theorem fermiVelocity_metric (r s a b : ℝ) :
    poincareTangentNormSq (fermiPoint r s) (fermiVelocity r s a b) =
      a ^ 2 + Real.cosh r ^ 2 * b ^ 2 := by
  have hc : Real.cosh r ≠ 0 := ne_of_gt (Real.cosh_pos r)
  have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
  have hy : Real.exp s / Real.cosh r ≠ 0 := div_ne_zero he hc
  have hv : fermiVelocity r s a b =
      ((Real.exp s / Real.cosh r) * (a / Real.cosh r + Real.sinh r * b),
        (Real.exp s / Real.cosh r) * (-Real.sinh r * a / Real.cosh r + b)) := by
    apply Prod.ext <;> dsimp [fermiVelocity] <;> field_simp
  rw [hv]
  unfold poincareTangentNormSq
  change ((Real.exp s / Real.cosh r * (a / Real.cosh r + Real.sinh r * b)) ^ 2 +
    (Real.exp s / Real.cosh r * (-Real.sinh r * a / Real.cosh r + b)) ^ 2) /
    (Real.exp s / Real.cosh r) ^ 2 = _
  rw [show (Real.exp s / Real.cosh r * (a / Real.cosh r + Real.sinh r * b)) ^ 2 +
      (Real.exp s / Real.cosh r * (-Real.sinh r * a / Real.cosh r + b)) ^ 2 =
      (Real.exp s / Real.cosh r) ^ 2 *
        ((a / Real.cosh r + Real.sinh r * b) ^ 2 +
          (-Real.sinh r * a / Real.cosh r + b) ^ 2) by ring,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)]
  calc
    _ = a ^ 2 * ((1 + Real.sinh r ^ 2) / Real.cosh r ^ 2) +
        b ^ 2 * (1 + Real.sinh r ^ 2) := by ring
    _ = _ := by
      rw [show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq r]]
      field_simp

/-- Replacing s by ell*theta yields the paper's physical, period-one metric. -/
theorem fermiVelocity_metric_period_one (ell r theta a b : ℝ) :
    poincareTangentNormSq (fermiPoint r (ell * theta))
      (fermiVelocity r (ell * theta) a (ell * b)) =
      a ^ 2 + (ell * Real.cosh r) ^ 2 * b ^ 2 := by
  rw [fermiVelocity_metric]
  ring

end WP.V5.Stage1.FermiCollar
