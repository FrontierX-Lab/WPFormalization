import Papers.WP.Proof.Geometry.ActualFermiCollar.RadialConductance

/-! Angular averaging on the complete period-one Fermi rectangle.

The explicit normal derivatives are genuine slice derivatives, not desired
energy estimates. The actual surface chart and H¹ identification are separate.
-/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

/-- Coordinates in this product measure are (theta,r); theta has total mass one. -/
def rectangleMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-R) R))

def angularAverage (u : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ theta in Icc (0 : ℝ) 1, u (r, theta)

/-- The exact Dirichlet integrand for dr²+ell²*cosh(r)²*dtheta². -/
def fullCollarEnergy (ell R : ℝ) (ur ut : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, ell * Real.cosh p.2 * ur (p.2, p.1) ^ 2 +
    (ell * Real.cosh p.2)⁻¹ * ut (p.2, p.1) ^ 2 ∂rectangleMeasure R

theorem continuous_integrable_rectangle (R : ℝ) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) : Integrable f (rectangleMeasure R) := by
  unfold rectangleMeasure
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem rectangle_inverse_weight_integral (ell R : ℝ) (hR : 0 ≤ R) :
    (∫ p, (ell * Real.cosh p.2)⁻¹ ∂rectangleMeasure R) =
      ell⁻¹ * fullResistance R := by
  have hab : -R ≤ R := by linarith
  have h := integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
    (ν := volume.restrict (Icc (-R) R)) (fun _ => (1 : ℝ))
    (fun r => (ell * Real.cosh r)⁻¹)
  simp only [one_mul] at h
  unfold rectangleMeasure
  rw [h]
  have hi : (∫ r in Icc (-R) R, (ell * Real.cosh r)⁻¹) =
      ell⁻¹ * fullResistance R := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      inverse_weight_integral]
  rw [hi]
  norm_num

/-- Fubini and FTC preserve the entire angular-average endpoint difference. -/
theorem rectangle_radial_integral (R : ℝ) (hR : 0 ≤ R)
    (u ur : ℝ × ℝ → ℝ) (hu : Continuous u) (hur : Continuous ur)
    (hderiv : ∀ r theta, HasDerivAt (fun s => u (s, theta)) (ur (r, theta)) r) :
    (∫ p, ur (p.2, p.1) ∂rectangleMeasure R) =
      angularAverage u R - angularAverage u (-R) := by
  have hab : -R ≤ R := by linarith
  have hc : Continuous (fun p : ℝ × ℝ => ur (p.2, p.1)) := by fun_prop
  rw [rectangleMeasure, integral_prod _ (continuous_integrable_rectangle R _ hc)]
  have hftc : ∀ theta, (∫ r in Icc (-R) R, ur (r, theta)) =
      u (R, theta) - u (-R, theta) := by
    intro theta
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r theta)
      ((hur.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
  simp_rw [hftc]
  exact integral_sub
    ((hu.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
    ((hu.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)

/-- The M.6 full-collar radial lower bound, for normal C¹ slice data. -/
theorem angular_average_energy_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (u ur ut : ℝ × ℝ → ℝ) (hu : Continuous u) (hur : Continuous ur)
    (hut : Continuous ut)
    (hderiv : ∀ r theta, HasDerivAt (fun s => u (s, theta)) (ur (r, theta)) r) :
    conductance ell R * (angularAverage u R - angularAverage u (-R)) ^ 2 ≤
      fullCollarEnergy ell R ur ut := by
  have hr : Continuous (fun p : ℝ × ℝ => ur (p.2, p.1)) := by fun_prop
  have he : Continuous (fun p : ℝ × ℝ =>
      ell * Real.cosh p.2 * ur (p.2, p.1) ^ 2) := by fun_prop
  have hi : Continuous (fun p : ℝ × ℝ => (ell * Real.cosh p.2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro p
    exact ne_of_gt (mul_pos hell (Real.cosh_pos p.2))
  have ht : Continuous (fun p : ℝ × ℝ =>
      (ell * Real.cosh p.2)⁻¹ * ut (p.2, p.1) ^ 2) := by fun_prop
  have hI := fullResistance_pos R hR
  have hwi := rectangle_inverse_weight_integral ell R hR.le
  have hpos : 0 < ∫ p, (ell * Real.cosh p.2)⁻¹ ∂rectangleMeasure R := by
    rw [hwi]
    exact mul_pos (inv_pos.mpr hell) hI
  have hc := weighted_integral_cauchy (rectangleMeasure R)
    (fun p => ell * Real.cosh p.2) (fun p => ur (p.2, p.1))
    (Filter.Eventually.of_forall (fun p => mul_pos hell (Real.cosh_pos p.2)))
    (continuous_integrable_rectangle R _ hr) (continuous_integrable_rectangle R _ he)
    (continuous_integrable_rectangle R _ hi) hpos
  rw [rectangle_radial_integral R hR.le u ur hu hur hderiv, hwi] at hc
  have hscaled := mul_le_mul_of_nonneg_left hc hell.le
  have hs : ell * (ell⁻¹ * fullResistance R *
      (∫ p, ell * Real.cosh p.2 * ur (p.2, p.1) ^ 2 ∂rectangleMeasure R)) =
      fullResistance R *
      (∫ p, ell * Real.cosh p.2 * ur (p.2, p.1) ^ 2 ∂rectangleMeasure R) := by
    field_simp
  rw [hs] at hscaled
  have hrad : conductance ell R *
      (angularAverage u R - angularAverage u (-R)) ^ 2 ≤
      ∫ p, ell * Real.cosh p.2 * ur (p.2, p.1) ^ 2 ∂rectangleMeasure R := by
    unfold conductance
    rw [div_mul_eq_mul_div, div_le_iff₀ hI]
    nlinarith
  apply hrad.trans
  apply integral_mono (continuous_integrable_rectangle R _ he)
    (continuous_integrable_rectangle R _ (he.add ht))
  intro p
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr
    (mul_pos hell (Real.cosh_pos p.2)).le) (sq_nonneg _))

/-- Radial functions retain the full circle of mass one, with no factor two. -/
theorem fullCollarEnergy_radial (ell R : ℝ) (hR : 0 ≤ R) (du : ℝ → ℝ) :
    fullCollarEnergy ell R (fun p => du p.1) (fun _ => 0) = radialEnergy ell R du := by
  have hab : -R ≤ R := by linarith
  unfold fullCollarEnergy rectangleMeasure radialEnergy
  norm_num only [zero_pow, mul_zero, add_zero]
  have h := integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
    (ν := volume.restrict (Icc (-R) R)) (fun _ => (1 : ℝ))
    (fun r => ell * Real.cosh r * du r ^ 2)
  simp only [one_mul] at h
  rw [h]
  norm_num
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- The actual radial trial has exactly the source edge energy. -/
theorem harmonic_fullCollarEnergy (ell R p q : ℝ) (hR : 0 < R) :
    fullCollarEnergy ell R
      (fun z => deriv (harmonicRadial R p q) z.1) (fun _ => 0) =
      conductance ell R * (q - p) ^ 2 := by
  rw [fullCollarEnergy_radial ell R hR.le, harmonicRadial_energy ell R p q hR]

/-- Both boundary averages of this period-one trial are the original core values. -/
theorem harmonic_angular_averages (R p q : ℝ) (hR : 0 < R) :
    angularAverage (fun z => harmonicRadial R p q z.1) (-R) = p ∧
    angularAverage (fun z => harmonicRadial R p q z.1) R = q := by
  simp [angularAverage, harmonicRadial_left, harmonicRadial_right R p q hR]

end WP.V5.Stage1.FermiCollar
