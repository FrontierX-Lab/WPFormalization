import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv

/-! The exact infinitesimal metric in the length-one cusp, computed from
the genuine orbit distance by its local upper-half-plane lift. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

private def coordinateLine (s t a b : ℝ) (u : ℝ) : ℍ :=
  horizontalCoordinates.symm (s + u * a, t + u * b)

private theorem coordinateLine_continuous (s t a b : ℝ) : Continuous (coordinateLine s t a b) :=
  horizontalCoordinates.symm.continuous.comp
    ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))

private theorem coordinateLine_deriv (s t a b : ℝ) :
    HasDerivAt (fun u : ℝ => (coordinateLine s t a b u : ℂ))
      ((a : ℂ) + (Real.exp t * b : ℝ) * Complex.I) 0 := by
  let f : ℝ → ℝ := fun u => s + u * a
  let g : ℝ → ℝ := fun u => t + u * b
  have hF : HasDerivAt f a 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add s
  have hG : HasDerivAt g b 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add t
  have hD := hF.ofReal_comp.add ((hG.exp.ofReal_comp).mul_const Complex.I)
  have he : (fun u : ℝ => (f u : ℂ) + (Real.exp (g u) : ℂ) * Complex.I) =
      fun u : ℝ => (coordinateLine s t a b u : ℂ) := by
    funext u
    change ((s + u * a : ℝ) : ℂ) + (Real.exp (t + u * b) : ℂ) * Complex.I =
      ⟨s + u * a, Real.exp (t + u * b)⟩
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero]
  change HasDerivAt (fun u : ℝ => (f u : ℂ) + (Real.exp (g u) : ℂ) * Complex.I)
    _ 0 at hD
  rw [he] at hD
  simpa [g] using hD

private theorem scaled_coordinateLine_tangent_norm (t a b : ℝ) :
    ‖(a : ℂ) + (Real.exp t * b : ℝ) * Complex.I‖ / Real.exp t =
      Real.sqrt (b ^ 2 + Real.exp (-2 * t) * a ^ 2) := by
  have hExp : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ 2 := by
    rw [show -2 * t = (-t) + (-t) by ring, Real.exp_add, Real.exp_neg, pow_two]
  rw [hExp]
  have ht := Real.exp_pos t
  have hNorm := norm_nonneg ((a : ℂ) + (Real.exp t * b : ℝ) * Complex.I)
  have hSq : 0 ≤ b ^ 2 + (Real.exp t)⁻¹ ^ 2 * a ^ 2 := by positivity
  apply (sq_eq_sq₀ (div_nonneg hNorm ht.le) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Complex.sq_norm, Real.sq_sqrt hSq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add,
    mul_one, add_zero]
  field_simp
  ring

private theorem coordinateLine_metric_speed (s t a b : ℝ) :
    Tendsto (fun u : ℝ => dist (coordinateLine s t a b 0) (coordinateLine s t a b u) / |u|)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt (b ^ 2 + Real.exp (-2 * t) * a ^ 2))) := by
  let w := coordinateLine s t a b
  let d : ℝ → ℝ := fun u => dist (w 0 : ℂ) (w u : ℂ)
  let r : ℝ → ℝ := fun u => Real.sqrt ((w 0).im * (w u).im)
  have hr0 : r 0 = Real.exp t := by
    change Real.sqrt (Real.exp (t + 0 * b) * Real.exp (t + 0 * b)) = Real.exp t
    rw [zero_mul, add_zero, ← pow_two, Real.sqrt_sq (Real.exp_pos t).le]
  have hr (u : ℝ) : 0 < r u := Real.sqrt_pos.2 (mul_pos (w 0).im_pos (w u).im_pos)
  have hR : Tendsto r (𝓝 (0 : ℝ)) (𝓝 (r 0)) := by
    have hc : Continuous r := Real.continuous_sqrt.comp
      (continuous_const.mul (UpperHalfPlane.continuous_im.comp
        (coordinateLine_continuous s t a b)))
    exact hc.tendsto 0
  have hD : Tendsto d (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous d := continuous_const.dist
      (UpperHalfPlane.continuous_coe.comp (coordinateLine_continuous s t a b))
    simpa [d] using hc.tendsto 0
  have hr2 : 2 * r 0 ≠ 0 := mul_ne_zero (by norm_num) (hr 0).ne'
  have hArg : Tendsto (fun u => d u / (2 * r u)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    change Tendsto (d / (fun u => 2 * r u)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))
    simpa only [zero_div] using hD.div (tendsto_const_nhds.mul hR) hr2
  have hAr : ContinuousAt (dslope Real.arsinh 0) 0 :=
    continuousAt_dslope_same.mpr (Real.hasDerivAt_arsinh 0).differentiableAt
  have hAr0 : dslope Real.arsinh 0 0 = 1 := by
    rw [dslope_same, (Real.hasDerivAt_arsinh 0).deriv]
    norm_num
  have hArgAr : Tendsto (fun u => dslope Real.arsinh 0 (d u / (2 * r u)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    rw [← hAr0]
    exact hAr.tendsto.comp (hArg.mono_left nhdsWithin_le_nhds)
  have hSlope : Tendsto (fun u => d u / |u|) (𝓝[≠] (0 : ℝ))
      (𝓝 ‖(a : ℂ) + (Real.exp t * b : ℝ) * Complex.I‖) := by
    apply ((coordinateLine_deriv s t a b).tendsto_slope_zero.norm).congr'
    exact Filter.Eventually.of_forall (fun u => by
      simp only [zero_add, norm_smul, Real.norm_eq_abs, abs_inv, d]
      rw [Complex.dist_eq, norm_sub_rev, div_eq_inv_mul])
  have hProduct := (hSlope.div (hR.mono_left nhdsWithin_le_nhds) (hr 0).ne').mul hArgAr
  rw [mul_one, hr0, scaled_coordinateLine_tangent_norm] at hProduct
  apply hProduct.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ (0 : ℝ) := hu
  have he := sub_smul_dslope_of_zero Real.arsinh_zero (d u / (2 * r u))
  simp only [sub_zero, smul_eq_mul] at he
  change d u / |u| / r u * dslope Real.arsinh 0 (d u / (2 * r u)) = dist (w 0) (w u) / |u|
  rw [UpperHalfPlane.dist_eq]
  change d u / |u| / r u * dslope Real.arsinh 0 (d u / (2 * r u)) =
    2 * Real.arsinh (d u / (2 * r u)) / |u|
  rw [← he]
  field_simp [(hr u).ne', abs_ne_zero.mpr hu0]

/-- The metric speed in the true local logarithmic cusp chart is the norm
for the quadratic form dt² + exp(-2t) ds². The limit is taken in the actual
ambient orbit metric, with the same genuine SL frame as its cusp area. -/
theorem actual_unit_cusp_coordinate_metric_speed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (s t a b : ℝ) :
    Tendsto (fun u : ℝ =>
      dist (OrbitSurface.projection Γ (P • horizontalCoordinates.symm (s, t)))
        (OrbitSurface.projection Γ (P • horizontalCoordinates.symm (s + u * a, t + u * b))) / |u|)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt (b ^ 2 + Real.exp (-2 * t) * a ^ 2))) := by
  let z := P • coordinateLine s t a b 0
  let w : ℝ → ℍ := fun u => P • coordinateLine s t a b u
  obtain ⟨r, hr, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  have hw : Continuous w := (continuous_const_smul P).comp (coordinateLine_continuous s t a b)
  have hb : ∀ᶠ u in 𝓝[≠] (0 : ℝ), w u ∈ ball z r :=
    ((hw.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) (ball_mem_nhds z hr)
  apply (coordinateLine_metric_speed s t a b).congr'
  filter_upwards [hb] with u hu
  have hdist := hIso.dist_eq (⟨z, mem_ball_self hr⟩ : ball z r) ⟨w u, hu⟩
  change dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ (w u)) =
    dist z (w u) at hdist
  rw [show horizontalCoordinates.symm (s, t) = coordinateLine s t a b 0 by
    simp [coordinateLine], ← show z = P • coordinateLine s t a b 0 from rfl]
  change dist (coordinateLine s t a b 0) (coordinateLine s t a b u) / |u| =
    dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ (w u)) / |u|
  rw [hdist]
  simp only [z, w, (isometry_smul ℍ P).dist_eq]

end WP.Geometry.HyperbolicCusps
