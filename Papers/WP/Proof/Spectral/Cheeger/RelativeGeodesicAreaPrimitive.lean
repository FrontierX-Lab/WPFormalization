import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The area primitives in the coordinate covers used to straighten the
interface in Lemma M.1. Their pointwise bounds use the physical tangent
metric. The estimates apply to the traced annulus with its orientation. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Stage1.FermiCollar
open scoped Topology UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

private theorem abs_le_euclidean_speed (a b : ℝ) :
    |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply (Real.le_sqrt (abs_nonneg b) (by positivity)).2
  rw [sq_abs]
  linarith [sq_nonneg a]

private theorem angular_pairing_le_speed (a b p w : ℝ) (h : |p| ≤ |w|) :
    |p * b| ≤ Real.sqrt (a ^ 2 + (w * b) ^ 2) := by
  calc
    |p * b| = |p| * |b| := abs_mul _ _
    _ ≤ |w| * |b| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = |w * b| := (abs_mul _ _).symm
    _ ≤ _ := abs_le_euclidean_speed _ _

/-- Coefficient of `dθ` in the area primitive on the period-one Fermi chart. -/
def fermiPrimitiveCoefficient (ell r : ℝ) : ℝ := ell * Real.sinh r

/-- Its radial derivative is the physical Fermi area density. -/
theorem fermiPrimitiveCoefficient_derivative (ell r : ℝ) :
    HasDerivAt (fermiPrimitiveCoefficient ell) (ell * Real.cosh r) r :=
  (Real.hasDerivAt_sinh r).const_mul ell

@[simp] theorem fermiPrimitiveCoefficient_axis (ell : ℝ) :
    fermiPrimitiveCoefficient ell 0 = 0 := by simp [fermiPrimitiveCoefficient]

/-- Evaluation of the primitive is bounded by the speed in the actual
upper-half-plane metric, after the period-one Fermi coordinate change. -/
theorem fermiPrimitive_pairing_le_speed (ell r θ a b : ℝ) :
    |fermiPrimitiveCoefficient ell r * b| ≤
      Real.sqrt (poincareTangentNormSq (fermiPoint r (ell * θ))
        (fermiVelocity r (ell * θ) a (ell * b))) := by
  rw [fermiVelocity_metric_period_one]
  have hs : |Real.sinh r| ≤ |Real.cosh r| := by
    apply sq_le_sq.mp
    linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [show (ell * Real.cosh r) ^ 2 * b ^ 2 = (ell * Real.cosh r * b) ^ 2 by ring]
  apply angular_pairing_le_speed
  simpa only [fermiPrimitiveCoefficient, abs_mul] using
    mul_le_mul_of_nonneg_left hs (abs_nonneg ell)

/-- Coefficient of `dx` in the parabolic area primitive `dx/y`. -/
def parabolicPrimitiveCoefficient (y : ℝ) : ℝ := y⁻¹

/-- The orientation `dx ∧ dy` reverses the sign of this derivative. -/
theorem parabolicPrimitiveCoefficient_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt parabolicPrimitiveCoefficient (-(y ^ 2)⁻¹) y := by
  have h := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id y) hy.ne'
  have he : (fun _ : ℝ => (1 : ℝ)) / id = parabolicPrimitiveCoefficient := by
    funext t
    exact one_div t
  rw [he] at h
  simpa only [id_eq, zero_mul, one_mul, zero_sub, neg_div, one_div] using h

/-- The parabolic primitive is bounded by actual hyperbolic speed. -/
theorem parabolicPrimitive_pairing_le_speed (z : ℍ) (v : ℝ × ℝ) :
    |parabolicPrimitiveCoefficient z.im * v.1| ≤
      Real.sqrt (poincareTangentNormSq z v) := by
  rw [poincareTangentNormSq, Real.sqrt_div (by positivity), Real.sqrt_sq z.im_pos.le]
  rw [parabolicPrimitiveCoefficient, abs_mul, abs_inv, abs_of_pos z.im_pos, mul_comm,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (by simpa [add_comm] using abs_le_euclidean_speed v.2 v.1) z.im_pos.le

/-- Coefficient of `dθ` in the polar primitive about the contraction point. -/
def polarPrimitiveCoefficient (r : ℝ) : ℝ := Real.cosh r - 1

theorem polarPrimitiveCoefficient_derivative (r : ℝ) :
    HasDerivAt polarPrimitiveCoefficient (Real.sinh r) r :=
  (Real.hasDerivAt_cosh r).sub_const 1

@[simp] theorem polarPrimitiveCoefficient_center : polarPrimitiveCoefficient 0 = 0 := by
  simp [polarPrimitiveCoefficient]

/-- The polar primitive has norm at most one for the polar tangent metric. -/
theorem polarPrimitive_pairing_le_speed (r a b : ℝ) (hr : 0 ≤ r) :
    |polarPrimitiveCoefficient r * b| ≤ Real.sqrt (a ^ 2 + (Real.sinh r * b) ^ 2) := by
  apply angular_pairing_le_speed
  rw [polarPrimitiveCoefficient, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh r)),
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr)]
  have h : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  calc
    Real.cosh r - 1 ≤ Real.cosh r - Real.exp (-r) := sub_le_sub_left h _
    _ = Real.sinh r := by linarith [Real.cosh_sub_sinh r]

/-- A pointwise hyperbolic speed bound yields the corresponding bound on
the signed boundary integral, preserving its orientation until the absolute
value is taken. -/
theorem abs_traceIntegral_le_length {a b : ℝ} (hab : a ≤ b)
    {pairing speed : ℝ → ℝ} (hp : Continuous pairing) (hs : Continuous speed)
    (h : ∀ t, |pairing t| ≤ speed t) :
    |∫ t in a..b, pairing t| ≤ ∫ t in a..b, speed t := by
  exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hp.abs.intervalIntegrable a b)
      (hs.intervalIntegrable a b)
      (fun t _ => h t))

/-- The term on a parallel curve tends to zero as its radius tends to the
axis. The angular displacement is arbitrary, hence includes period one. -/
theorem fermiParallelTrace_tendsto_zero (ell winding : ℝ) :
    Tendsto (fun r => fermiPrimitiveCoefficient ell r * winding) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun r => fermiPrimitiveCoefficient ell r * winding) := by
    unfold fermiPrimitiveCoefficient
    fun_prop
  simpa using h.continuousAt.tendsto (x := (0 : ℝ))

/-- The primitive contribution of a horocycle at height `y` is `period/y`. -/
theorem parabolicHorocycleTrace_tendsto_zero (period : ℝ) :
    Tendsto (fun y => parabolicPrimitiveCoefficient y * period) atTop (𝓝 0) := by
  simpa only [parabolicPrimitiveCoefficient, zero_mul] using
    (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)).mul_const period

/-- The primitive contribution of a shrinking polar circle tends to zero. -/
theorem polarCircleTrace_tendsto_zero (angle : ℝ) :
    Tendsto (fun r => polarPrimitiveCoefficient r * angle) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun r => polarPrimitiveCoefficient r * angle) := by
    unfold polarPrimitiveCoefficient
    fun_prop
  simpa using h.continuousAt.tendsto (x := (0 : ℝ))

end WP.Spectral.RelativeGeodesic
