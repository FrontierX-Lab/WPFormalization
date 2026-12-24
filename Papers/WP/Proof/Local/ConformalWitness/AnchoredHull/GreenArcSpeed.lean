import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenRegularCoordinates
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Two-point physical speed of a genuine differentiable arc, measured in the
original quotient metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

private def arsinhRatio (x : ℝ) : ℝ :=
  Function.update (fun q => Real.arsinh q / q) 0 1 x

private theorem arsinhRatio_continuousAt_zero : ContinuousAt arsinhRatio 0 := by
  have h : HasDerivAt Real.arsinh 1 0 := by simpa using Real.hasDerivAt_arsinh 0
  unfold arsinhRatio
  convert h.continuousAt_div using 1
  simp only [Real.arsinh_zero, sub_zero]

private theorem arsinhRatio_mul (x : ℝ) : arsinhRatio x * x = Real.arsinh x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [arsinhRatio, Function.update_of_ne hx, div_mul_cancel₀ _ hx]

private def hyperbolicSecantScale (z w : ℍ) : ℝ :=
  let y := Real.sqrt (z.im * w.im)
  arsinhRatio (dist (z : ℂ) (w : ℂ) / (2 * y)) / y

private theorem dist_eq_hyperbolicSecantScale (z w : ℍ) :
    dist z w = hyperbolicSecantScale z w * dist (z : ℂ) (w : ℂ) := by
  let y := Real.sqrt (z.im * w.im)
  have hy : y ≠ 0 := (Real.sqrt_pos.2 (mul_pos z.im_pos w.im_pos)).ne'
  let D := dist (z : ℂ) (w : ℂ)
  change 2 * Real.arsinh (D / (2 * y)) = (arsinhRatio (D / (2 * y)) / y) * D
  rw [← arsinhRatio_mul]
  field_simp

private theorem hyperbolicSecantScale_tendsto (z : ℍ) :
    Tendsto (fun p : ℍ × ℍ => hyperbolicSecantScale p.1 p.2) (𝓝 (z, z)) (𝓝 z.im⁻¹) := by
  let Y (p : ℍ × ℍ) := Real.sqrt (p.1.im * p.2.im)
  let D (p : ℍ × ℍ) := dist (p.1 : ℂ) (p.2 : ℂ)
  have hY : Continuous Y := Real.continuous_sqrt.comp
    ((UpperHalfPlane.continuous_im.comp continuous_fst).mul
      (UpperHalfPlane.continuous_im.comp continuous_snd))
  have hY0 : Y (z, z) = z.im := Real.sqrt_mul_self z.im_pos.le
  have hD : Continuous D := (UpperHalfPlane.continuous_coe.comp continuous_fst).dist
    (UpperHalfPlane.continuous_coe.comp continuous_snd)
  have hYT : Tendsto Y (𝓝 (z, z)) (𝓝 z.im) := hY0 ▸ hY.continuousAt
  have hD0 : D (z, z) = 0 := dist_self _
  have hDT : Tendsto D (𝓝 (z, z)) (𝓝 0) := hD0 ▸ hD.continuousAt
  have h2 : 2 * z.im ≠ 0 := by positivity
  have hR : Tendsto (fun p => D p / (2 * Y p)) (𝓝 (z,z)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_div, Pi.div_def] using hDT.div (tendsto_const_nhds.mul hYT) h2
  have hRT : Tendsto (fun p => arsinhRatio (D p / (2 * Y p))) (𝓝 (z,z)) (𝓝 (1 : ℝ)) := by
    simpa only [arsinhRatio, Function.update_self, Function.comp_def] using
      (arsinhRatio_continuousAt_zero.tendsto.comp hR)
  simpa only [hyperbolicSecantScale, D, Y, one_div, Pi.div_def] using hRT.div hYT z.im_pos.ne'

private def complexArcSecant (g : ℝ → ℂ) (v : ℂ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = p.2 then ‖v‖ else dist (g p.1) (g p.2) / dist p.1 p.2

private theorem complexArcSecant_tendsto (g : ℝ → ℂ) (v : ℂ) (t : ℝ)
    (h : HasStrictDerivAt g v t) :
    Tendsto (complexArcSecant g v) (𝓝 (t,t)) (𝓝 ‖v‖) := by
  have hR := hasFDerivAtFilter_iff_tendsto.mp h.hasStrictFDerivAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hR ε hε] with p hp
  by_cases he : p.1 = p.2
  · simpa [complexArcSecant, he] using hε
  have hD : 0 < dist p.1 p.2 := dist_pos.mpr he
  let A := g p.1 - g p.2
  let B := (p.1 - p.2) • v
  have hB : ‖B‖ = dist p.1 p.2 * ‖v‖ := by
    change ‖(p.1 - p.2) • v‖ = _
    rw [norm_smul, dist_eq_norm]
  have hRatio : norm A / dist p.1 p.2 - ‖v‖ = (‖A‖ - ‖B‖) / dist p.1 p.2 := by
    rw [hB, sub_div, mul_comm (dist p.1 p.2), mul_div_cancel_right₀ _ hD.ne']
  rw [complexArcSecant, ite_eq_right he, Real.dist_eq]
  rw [show dist (g p.1) (g p.2) = ‖A‖ from dist_eq_norm _ _, hRatio, abs_div,
    abs_of_pos hD]
  have hErr : ‖A - B‖ / dist p.1 p.2 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hp
    simpa only [A, B, ContinuousLinearMap.toSpanSingleton_apply, dist_eq_norm, div_eq_inv_mul]
      using hp
  exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hD.le).trans_lt hErr

/-- The true quotient distance on an original smooth lifted arc has the
two-point physical speed `‖γ'‖ / Im γ`, uniformly near each parameter. -/
theorem actual_quotient_arc_has_two_point_speed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : ℝ → ℍ) (v : ℂ) (t : ℝ)
    (hγ : HasStrictDerivAt (fun x => (γ x : ℂ)) v t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ q ∈ ball t r,
      (‖v‖ / (γ t).im - ε) * dist s q ≤
          dist (OrbitSurface.projection Γ (γ s)) (OrbitSurface.projection Γ (γ q)) ∧
      dist (OrbitSurface.projection Γ (γ s)) (OrbitSurface.projection Γ (γ q)) ≤
          (‖v‖ / (γ t).im + ε) * dist s q := by
  let g (x : ℝ) := (γ x : ℂ)
  have hC : ContinuousAt γ t :=
    UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr hγ.hasStrictFDerivAt.continuousAt
  have hPair : Tendsto (fun p : ℝ × ℝ => (γ p.1, γ p.2)) (𝓝 (t,t))
      (𝓝 (γ t, γ t)) :=
    (hC.tendsto.comp (continuous_fst.continuousAt (x := (t,t))).tendsto).prodMk_nhds
      (hC.tendsto.comp (continuous_snd.continuousAt (x := (t,t))).tendsto)
  have hT := (hyperbolicSecantScale_tendsto (γ t)).comp hPair
  have hLimit : Tendsto (fun p : ℝ × ℝ => complexArcSecant g v p *
      hyperbolicSecantScale (γ p.1) (γ p.2)) (𝓝 (t,t)) (𝓝 (‖v‖ / (γ t).im)) :=
    (div_eq_mul_inv ‖v‖ (γ t).im).symm ▸ (complexArcSecant_tendsto g v t hγ).mul hT
  obtain ⟨ρ, hρ, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (γ t)
  have hNh : γ ⁻¹' ball (γ t) ρ ∈ 𝓝 t := hC.preimage_mem_nhds (ball_mem_nhds _ hρ)
  have hPairNh : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), γ p.1 ∈ ball (γ t) ρ ∧
      γ p.2 ∈ ball (γ t) ρ :=
    Eventually.and
      ((continuous_fst.continuousAt : ContinuousAt Prod.fst (t,t)).preimage_mem_nhds hNh)
      ((continuous_snd.continuousAt : ContinuousAt Prod.snd (t,t)).preimage_mem_nhds hNh)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hLimit ε hε).and hPairNh)
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have hxy : (x,y) ∈ ball (t,t) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx,hy⟩
  obtain ⟨hNear, hX, hY⟩ := hR hxy
  by_cases hxy' : x = y
  · simp [hxy']
  have hD : 0 < dist x y := dist_pos.mpr hxy'
  have hEq := hIso.dist_eq (⟨γ x, hX⟩ : ball (γ t) ρ) ⟨γ y,hY⟩
  change dist (OrbitSurface.projection Γ (γ x)) (OrbitSurface.projection Γ (γ y)) =
    dist (γ x) (γ y) at hEq
  rw [dist_eq_hyperbolicSecantScale] at hEq
  simp only [complexArcSecant, hxy', ite_false, g, Real.dist_eq] at hNear
  have hNear' := abs_lt.mp hNear
  rw [← Real.dist_eq] at hNear'
  have heq : dist (OrbitSurface.projection Γ (γ x)) (OrbitSurface.projection Γ (γ y)) =
      ((dist (γ x : ℂ) (γ y : ℂ) / dist x y) * hyperbolicSecantScale (γ x) (γ y)) * dist x y := by
    rw [hEq]
    field_simp
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hNear'.1]) hD.le,
    mul_le_mul_of_nonneg_right (by linarith only [hNear'.2]) hD.le⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
