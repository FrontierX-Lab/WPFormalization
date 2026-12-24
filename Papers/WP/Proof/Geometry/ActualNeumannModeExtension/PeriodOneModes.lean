import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.OuterStripTransfer

/-! Literal period-one angular functions, their true derivatives, and the
full two-variable cylinder Dirichlet energy. Both integer orientations are
retained; the angular measure has mass one. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def circleMode (k : ℤ) (theta : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (k : ℝ) * theta : ℝ) * Complex.I)

theorem circleMode_norm (k : ℤ) (theta : ℝ) : ‖circleMode k theta‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem circleMode_periodic (k : ℤ) : Function.Periodic (circleMode k) 1 := by
  intro theta
  have harg : ((2 * Real.pi * (k : ℝ) * (theta + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (k : ℝ) * theta : ℝ) : ℂ) * Complex.I +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  unfold circleMode
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hasDerivAt_circleMode (k : ℤ) (theta : ℝ) :
    HasDerivAt (circleMode k)
      (circleMode k theta * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)) theta := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t)
      (2 * Real.pi * (k : ℝ)) theta := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id theta).const_mul
      (2 * Real.pi * (k : ℝ))
  exact (hlin.ofReal_comp.mul_const Complex.I).cexp

def cylinderMode (k : ℤ) (u : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := u p.1 * circleMode k p.2

theorem cylinderMode_radial_derivative (k : ℤ) (u : ℝ → ℂ)
    (hu : ContDiff ℝ 1 u) (x theta : ℝ) :
    deriv (fun s => cylinderMode k u (s, theta)) x = deriv u x * circleMode k theta := by
  simpa only [cylinderMode] using
    (((hu.differentiable (by norm_num)) x).hasDerivAt.mul_const (circleMode k theta)).deriv

theorem cylinderMode_angular_derivative (k : ℤ) (u : ℝ → ℂ) (x theta : ℝ) :
    deriv (fun t => cylinderMode k u (x, t)) theta =
      u x * (circleMode k theta * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)) := by
  exact ((hasDerivAt_circleMode k theta).const_mul (u x)).deriv

def cylinderDirichletEnergy (T : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  ∫ x in 0..T, ∫ theta in (0 : ℝ)..1,
    ‖deriv (fun s => v (s, theta)) x‖ ^ 2 +
      ‖deriv (fun t => v (x, t)) theta‖ ^ 2

/-- The frequency and normalization are derived from the actual circle
function, rather than assigned as a coefficient-energy convention. -/
theorem cylinderMode_energy (k : ℤ) (T : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    cylinderDirichletEnergy T (cylinderMode k u) =
      complexModeEnergy (2 * Real.pi * |(k : ℝ)|) T u := by
  unfold cylinderDirichletEnergy complexModeEnergy
  apply intervalIntegral.integral_congr
  intro x _
  have heq : (fun theta : ℝ =>
      ‖deriv (fun s => cylinderMode k u (s, theta)) x‖ ^ 2 +
        ‖deriv (fun t => cylinderMode k u (x, t)) theta‖ ^ 2) =
      fun _ => ‖deriv u x‖ ^ 2 + (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u x‖ ^ 2 := by
    funext theta
    rw [cylinderMode_radial_derivative k u hu, cylinderMode_angular_derivative]
    simp only [norm_mul, circleMode_norm, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, mul_pow, sq_abs]
    ring
  dsimp only
  rw [heq, intervalIntegral.integral_const]
  simp

theorem cylinder_free_mode_energy (k : ℤ) (T : ℝ) (c : ℂ) :
    cylinderDirichletEnergy T
      (cylinderMode k (complexFreeMode (2 * Real.pi * |(k : ℝ)|) T c)) =
      (2 * Real.pi * |(k : ℝ)|) *
        Real.tanh ((2 * Real.pi * |(k : ℝ)|) * T) * ‖c‖ ^ 2 := by
  rw [cylinderMode_energy _ _ _ (contDiff_complexFreeMode _ _ _), complexFreeMode_energy]

theorem physical_cylinder_outer_strip_mode_transfer (ell R Tin : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (hk : k ≠ 0) (c : ℂ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (htrace : u (outerStripConformalLength ell R) = c) :
    cylinderDirichletEnergy Tin
      (cylinderMode k (complexFreeMode (2 * Real.pi * |(k : ℝ)|) Tin c)) ≤
        2 * cylinderDirichletEnergy (outerStripConformalLength ell R) (cylinderMode k u) := by
  rw [cylinderMode_energy _ _ _ (contDiff_complexFreeMode _ _ _),
    cylinderMode_energy _ _ _ hu]
  exact physical_outer_strip_mode_transfer ell R Tin hell hR hsmall k hk c u hu htrace

end WP.V5.Stage1.FermiCollar
