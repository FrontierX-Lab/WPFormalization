import Papers.WP.Proof.Geometry.ActualFermiCollar.WeightedDirichlet

/-! Exact full-collar conductance and radial harmonic interpolation.
The circle coordinate has period one. The physical radial weight is ell*cosh(r).
-/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def fullResistance (R : ℝ) : ℝ := ∫ r in -R..R, (Real.cosh r)⁻¹

def conductance (ell R : ℝ) : ℝ := ell / fullResistance R

def radialEnergy (ell R : ℝ) (du : ℝ → ℝ) : ℝ :=
  ∫ r in -R..R, ell * Real.cosh r * du r ^ 2

theorem continuous_reciprocal_cosh : Continuous (fun r : ℝ => (Real.cosh r)⁻¹) :=
  Real.continuous_cosh.inv₀ (fun r => ne_of_gt (Real.cosh_pos r))

theorem fullResistance_pos (R : ℝ) (hR : 0 < R) : 0 < fullResistance R := by
  apply intervalIntegral.intervalIntegral_pos_of_pos
    (continuous_reciprocal_cosh.intervalIntegrable (-R) R)
  · intro r
    exact inv_pos.mpr (Real.cosh_pos r)
  · linarith

theorem inverse_weight_integral (ell R : ℝ) :
    (∫ r in -R..R, (ell * Real.cosh r)⁻¹) = ell⁻¹ * fullResistance R := by
  simp only [mul_inv_rev, mul_comm (Real.cosh _)⁻¹ ell⁻¹]
  exact intervalIntegral.integral_const_mul _ _

/-- The full endpoint jump has the source conductance ell/I, with no extra half. -/
theorem radial_endpoint_energy_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (u du : ℝ → ℝ) (hdu : ContinuousOn du (Icc (-R) R))
    (hu : ∀ r ∈ Icc (-R) R, HasDerivAt u (du r) r) :
    conductance ell R * (u R - u (-R)) ^ 2 ≤ radialEnergy ell R du := by
  have hab : -R ≤ R := by linarith
  have hdc : ContinuousOn du (uIcc (-R) R) := by rwa [uIcc_of_le hab]
  have hw : Continuous (fun r : ℝ => ell * Real.cosh r) := by fun_prop
  have hwi : Continuous (fun r : ℝ => (ell * Real.cosh r)⁻¹) :=
    hw.inv₀ (fun r => ne_of_gt (mul_pos hell (Real.cosh_pos r)))
  have hI : 0 < fullResistance R := fullResistance_pos R hR
  have hIell : 0 < ∫ r in -R..R, (ell * Real.cosh r)⁻¹ := by
    rw [inverse_weight_integral]
    exact mul_pos (inv_pos.mpr hell) hI
  have h := weighted_endpoint_bound (-R) R hab (fun r => ell * Real.cosh r) u du
    (fun r _ => mul_pos hell (Real.cosh_pos r)) hu
    hdc.intervalIntegrable (hw.continuousOn.mul (hdc.pow 2)).intervalIntegrable
    (hwi.intervalIntegrable (-R) R) hIell
  rw [inverse_weight_integral] at h
  have hscaled := mul_le_mul_of_nonneg_left h hell.le
  have heq : ell * (ell⁻¹ * fullResistance R * radialEnergy ell R du) =
      fullResistance R * radialEnergy ell R du := by
    field_simp
  change ell * (u R - u (-R)) ^ 2 ≤
    ell * (ell⁻¹ * fullResistance R * radialEnergy ell R du) at hscaled
  rw [heq] at hscaled
  unfold conductance
  rw [div_mul_eq_mul_div, div_le_iff₀ hI]
  nlinarith

def resistancePrimitive (r : ℝ) : ℝ := Real.arctan (Real.sinh r)

theorem hasDerivAt_resistancePrimitive (r : ℝ) :
    HasDerivAt resistancePrimitive (Real.cosh r)⁻¹ r := by
  have h := (Real.hasDerivAt_arctan (Real.sinh r)).comp r (Real.hasDerivAt_sinh r)
  have heq : 1 / (1 + Real.sinh r ^ 2) * Real.cosh r = (Real.cosh r)⁻¹ := by
    rw [show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
      nlinarith [Real.cosh_sq_sub_sinh_sq r]]
    field_simp
  change HasDerivAt (Real.arctan ∘ Real.sinh) (Real.cosh r)⁻¹ r
  simpa only [heq] using h

theorem fullResistance_eq_primitive (R : ℝ) :
    fullResistance R = resistancePrimitive R - resistancePrimitive (-R) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_resistancePrimitive r)
    (continuous_reciprocal_cosh.intervalIntegrable (-R) R)

/-- Actual affine interpolation in the conformal resistance coordinate. -/
def harmonicRadial (R p q r : ℝ) : ℝ :=
  p + (q - p) / fullResistance R *
    (resistancePrimitive r - resistancePrimitive (-R))

theorem harmonicRadial_left (R p q : ℝ) : harmonicRadial R p q (-R) = p := by
  simp [harmonicRadial]

theorem harmonicRadial_right (R p q : ℝ) (hR : 0 < R) :
    harmonicRadial R p q R = q := by
  rw [harmonicRadial, ← fullResistance_eq_primitive]
  rw [div_mul_cancel₀ _ (ne_of_gt (fullResistance_pos R hR))]
  ring

theorem hasDerivAt_harmonicRadial (R p q r : ℝ) :
    HasDerivAt (harmonicRadial R p q)
      ((q - p) / fullResistance R * (Real.cosh r)⁻¹) r := by
  exact (((hasDerivAt_resistancePrimitive r).sub_const _).const_mul _).const_add _

/-- Exact trial energy: the entire collar, not a half-collar or a pointwise bound. -/
theorem harmonicRadial_energy (ell R p q : ℝ) (hR : 0 < R) :
    radialEnergy ell R (deriv (harmonicRadial R p q)) =
      conductance ell R * (q - p) ^ 2 := by
  have heq : (fun r => ell * Real.cosh r * (deriv (harmonicRadial R p q) r) ^ 2) =
      (fun r => (ell * ((q - p) / fullResistance R) ^ 2) * (Real.cosh r)⁻¹) := by
    funext r
    rw [(hasDerivAt_harmonicRadial R p q r).deriv]
    field_simp
  unfold radialEnergy
  rw [heq, intervalIntegral.integral_const_mul]
  change ell * ((q - p) / fullResistance R) ^ 2 * fullResistance R = _
  unfold conductance
  field_simp [ne_of_gt (fullResistance_pos R hR)]

end WP.V5.Stage1.FermiCollar
