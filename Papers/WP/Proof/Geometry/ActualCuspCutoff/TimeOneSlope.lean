import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneAffineBound

/-! The compact-window pointwise bounds use the same moment at the center. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

theorem moment_control (p : ℍ) (gx gy : Plane → ℂ) (u : ℍ → ℂ) (C : ℝ)
    (hu : ∀ q, ‖u q‖ ≤ tailWeight p q * (C * ‖normalizedWeakGradient gx gy q‖)) :
    ENNReal.ofReal (‖∫ q, u q‖ ^ 2) ≤ ENNReal.ofReal (C ^ 2) * moment gx gy p := by
  let v := fun q => (tailWeight p q)⁻¹ • u q
  let _ := tailLaw_probability p
  have he : (∫ q, v q ∂tailLaw p) = ∫ q, u q := by
    rw [tailLaw, integral_withDensity_eq_integral_toReal_smul (tailDensity_measurable_at p)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [tailDensity,v]
    rw [ENNReal.toReal_ofReal (tailWeight_pos p q).le,
      smul_inv_smul₀ (tailWeight_pos p q).ne']
  have hb (q : ℍ) : ‖v q‖ ≤ C * ‖normalizedWeakGradient gx gy q‖ := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (tailWeight_pos p q).le)]
    exact (inv_mul_le_iff₀ (tailWeight_pos p q)).mpr (hu q)
  have h := probability_moment (tailLaw p) v
  rw [he] at h
  refine h.trans ?_
  rw [tailLaw,lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (tailDensity_measurable_at p) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    moment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  simp only [Pi.mul_apply,physicalDensity]
  rw [mul_left_comm]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb q) 2)

def slopeCost (gx gy : Plane → ℂ) (p : ℍ) : ℝ :=
  comparison * Real.sqrt (moment gx gy p).toReal

theorem slopeCost_nonneg (gx gy : Plane → ℂ) (p : ℍ) : 0 ≤ slopeCost gx gy p :=
  mul_nonneg comparison_pos.le (Real.sqrt_nonneg _)

theorem weightedMean_slope (n : ℕ) {w : ℝ} (hw : 0 < w)
    {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun v => (g v : ℂ)) gx gy)
    (p z : ℍ) (hz : dist p z ≤ 1) (hm : moment gx gy p ≠ ⊤)
    (a b : ℝ)
    (hv : ∀ q : ℍ, |a + b * q.re| ≤ 4 * Real.cosh (dist z q) * q.im ∧
      |b * q.im| ≤ 4 * Real.cosh (dist z q) * q.im) :
    ‖fderiv ℝ (weightedMean (truncation n hw) g) (planeCoordinates z)
      (affineField a b (planeCoordinates z))‖ ≤ slopeCost gx gy p * (1 + w ^ 2)⁻¹ := by
  let u := fun q => pointKernel (truncation n hw) z q • fieldDerivative a b gx gy q
  let C := comparison * (1 + w ^ 2)⁻¹
  have hu (q : ℍ) : ‖u q‖ ≤ tailWeight p q * (C * ‖normalizedWeakGradient gx gy q‖) := by
    rw [show u q = _ from rfl, norm_smul]
    apply (mul_le_mul_of_nonneg_left (affine_norm_bound a b gx gy q _
      (Real.cosh_pos _).le (hv q).1 (hv q).2) (norm_nonneg _)).trans
    rw [← mul_assoc, ← mul_assoc (tailWeight p q)]
    exact mul_le_mul_of_nonneg_right (weighted_truncation n hw p z q hz)
      (norm_nonneg (normalizedWeakGradient gx gy q))
  have hb := moment_control p gx gy u C hu
  unfold u at hb
  rw [← field_integral (truncation n hw) h,Complex.norm_real] at hb
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hb
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hs := slopeCost_nonneg gx gy p
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine hh.trans_eq ?_
  unfold slopeCost C
  rw [mul_pow,mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  ring

end WP.V5.Spectral.PlanarCutoffs.TimeOne
