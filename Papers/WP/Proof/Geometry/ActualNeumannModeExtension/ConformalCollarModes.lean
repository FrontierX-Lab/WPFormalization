import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.PeriodOneModes

/-! Physical radial coordinate dr and conformal coordinate dt=dr/(ell*cosh r).
The exterior strip coordinate is reversed: t=0 at its outer free edge and
 t=T at the inner matching trace. No energy comparison is assumed. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def collarConformalCoordinate (ell r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, (ell * Real.cosh s)⁻¹

theorem continuous_conformal_density (ell : ℝ) (hell : ell ≠ 0) :
    Continuous (fun r : ℝ => (ell * Real.cosh r)⁻¹) :=
  (continuous_const.mul Real.continuous_cosh).inv₀
    (fun r => mul_ne_zero hell (ne_of_gt (Real.cosh_pos r)))

theorem hasDerivAt_collarConformalCoordinate (ell r : ℝ) (hell : ell ≠ 0) :
    HasDerivAt (collarConformalCoordinate ell) (ell * Real.cosh r)⁻¹ r := by
  have hc := continuous_conformal_density ell hell
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem contDiff_collarConformalCoordinate (ell : ℝ) (hell : ell ≠ 0) :
    ContDiff ℝ 1 (collarConformalCoordinate ell) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_collarConformalCoordinate ell r hell).differentiableAt, ?_⟩
  have heq : deriv (collarConformalCoordinate ell) =
      fun r => (ell * Real.cosh r)⁻¹ :=
    funext fun r => (hasDerivAt_collarConformalCoordinate ell r hell).deriv
  rw [heq]
  exact continuous_conformal_density ell hell

def outerConformalCoordinate (ell R r : ℝ) : ℝ :=
  ∫ s in r..R + 1, (ell * Real.cosh s)⁻¹

theorem hasDerivAt_outerConformalCoordinate (ell R r : ℝ) (hell : ell ≠ 0) :
    HasDerivAt (outerConformalCoordinate ell R) (-(ell * Real.cosh r)⁻¹) r := by
  have hc := continuous_conformal_density ell hell
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable r (R + 1))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The genuine radial/angular tensor-energy coefficient for one physical
period-one mode: ell*cosh r and its reciprocal, with no half factor. -/
def physicalModeEnergy (ell a lo hi : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ r in lo..hi, (ell * Real.cosh r) * ‖deriv f r‖ ^ 2 +
    (ell * Real.cosh r)⁻¹ * a ^ 2 * ‖f r‖ ^ 2

private theorem continuous_mode_density (a : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => ‖deriv u x‖ ^ 2 + a ^ 2 * ‖u x‖ ^ 2) :=
  ((hu.continuous_deriv le_rfl).norm.pow 2).add
    ((hu.continuous.norm.pow 2).const_mul (a ^ 2))

theorem physicalModeEnergy_inner (ell a R : ℝ) (hell : ell ≠ 0)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalModeEnergy ell a 0 R (u ∘ collarConformalCoordinate ell) =
      complexModeEnergy a (collarConformalCoordinate ell R) u := by
  have hder (r : ℝ) : deriv (u ∘ collarConformalCoordinate ell) r =
      (ell * Real.cosh r)⁻¹ • deriv u (collarConformalCoordinate ell r) :=
    ((((hu.differentiable (by norm_num)) _).hasDerivAt).scomp r
      (hasDerivAt_collarConformalCoordinate ell r hell)).deriv
  have heq : (fun r => (ell * Real.cosh r) *
      ‖deriv (u ∘ collarConformalCoordinate ell) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * ‖(u ∘ collarConformalCoordinate ell) r‖ ^ 2) =
      fun r => (‖deriv u (collarConformalCoordinate ell r)‖ ^ 2 +
        a ^ 2 * ‖u (collarConformalCoordinate ell r)‖ ^ 2) * (ell * Real.cosh r)⁻¹ := by
    funext r
    rw [hder, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [Function.comp_apply]
    field_simp [hell, ne_of_gt (Real.cosh_pos r)]
  rw [physicalModeEnergy, heq]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (fun r _ => hasDerivAt_collarConformalCoordinate ell r hell)
    (continuous_conformal_density ell hell).continuousOn (continuous_mode_density a u hu)
  simpa only [collarConformalCoordinate, intervalIntegral.integral_same, Function.comp_apply,
    complexModeEnergy] using hsub

theorem physicalModeEnergy_outer (ell a R : ℝ) (hell : ell ≠ 0)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalModeEnergy ell a R (R + 1) (u ∘ outerConformalCoordinate ell R) =
      complexModeEnergy a (outerStripConformalLength ell R) u := by
  have hder (r : ℝ) : deriv (u ∘ outerConformalCoordinate ell R) r =
      (-(ell * Real.cosh r)⁻¹) • deriv u (outerConformalCoordinate ell R r) :=
    ((((hu.differentiable (by norm_num)) _).hasDerivAt).scomp r
      (hasDerivAt_outerConformalCoordinate ell R r hell)).deriv
  have heq : (fun r => (ell * Real.cosh r) *
      ‖deriv (u ∘ outerConformalCoordinate ell R) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * ‖(u ∘ outerConformalCoordinate ell R) r‖ ^ 2) =
      fun r => -((‖deriv u (outerConformalCoordinate ell R r)‖ ^ 2 +
        a ^ 2 * ‖u (outerConformalCoordinate ell R r)‖ ^ 2) * (-(ell * Real.cosh r)⁻¹)) := by
    funext r
    rw [hder, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    dsimp only [Function.comp_apply]
    field_simp [hell, ne_of_gt (Real.cosh_pos r)]
  rw [physicalModeEnergy, heq, intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := R) (b := R + 1)
    (fun r _ => hasDerivAt_outerConformalCoordinate ell R r hell)
    (continuous_conformal_density ell hell).neg.continuousOn (continuous_mode_density a u hu)
  dsimp only [Function.comp_apply] at hsub
  rw [hsub]
  have hz : outerConformalCoordinate ell R (R + 1) = 0 := by
    simp only [outerConformalCoordinate, intervalIntegral.integral_same]
  have hT : outerConformalCoordinate ell R R = outerStripConformalLength ell R := rfl
  rw [hz, hT, intervalIntegral.integral_symm, neg_neg]
  rfl

/-- Literal physical-coordinate form of the paper's mode extension step.
The matching value c is at r=R on BOTH sides; the outer coordinate runs in
reverse, so its free edge r=R+1 corresponds to conformal t=0. -/
theorem physical_mode_extension_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (hk : k ≠ 0) (c : ℂ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (htrace : u (outerStripConformalLength ell R) = c) :
    physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) c ∘
        collarConformalCoordinate ell) ≤
      2 * physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1)
        (u ∘ outerConformalCoordinate ell R) := by
  rw [physicalModeEnergy_inner ell _ R hell.ne'
      _ (contDiff_complexFreeMode _ _ _), physicalModeEnergy_outer ell _ R hell.ne' u hu]
  exact physical_outer_strip_mode_transfer ell R _ hell hR hsmall k hk c u hu htrace

end WP.V5.Stage1.FermiCollar
