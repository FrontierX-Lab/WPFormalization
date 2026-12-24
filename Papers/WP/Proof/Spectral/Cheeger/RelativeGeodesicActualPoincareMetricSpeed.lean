import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! The right metric derivative in the original upper half plane and on
its actual quotient, in the same lifted parameter. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Function Metric Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.Spectral.RelativeGeodesic

/-- The actual metric speed of a differentiable lifted path. -/
theorem upperHalfPlane_right_metric_speed (q : ℝ → ℍ) (t : ℝ)
    (hq : DifferentiableAt ℝ (fun s => (q s : ℂ)) t) :
    Tendsto (fun s => dist (q s) (q t) / (s-t)) (𝓝[>] t)
      (𝓝 (‖deriv (fun s => (q s : ℂ)) t‖ / (q t).im)) := by
  let Q (s : ℝ) := (q s : ℂ)
  let B (s : ℝ) := Real.sqrt ((q s).im * (q t).im)
  let r (s : ℝ) := dist (Q s) (Q t) / (2 * B s)
  have hB (s : ℝ) : 0 < B s := Real.sqrt_pos.mpr (mul_pos (q s).im_pos (q t).im_pos)
  have hBAt : B t = (q t).im := by
    dsimp only [B]
    rw [← pow_two,Real.sqrt_sq (q t).im_pos.le]
  have hBc : ContinuousAt B t := Real.continuous_sqrt.continuousAt.comp
    ((Complex.continuous_im.continuousAt.comp hq.continuousAt).mul continuousAt_const)
  have hrAt : r t = 0 := by simp [r]
  have hrc : ContinuousAt r t :=
    (hq.continuousAt.dist continuousAt_const).div (continuousAt_const.mul hBc) (by positivity [hB t])
  have hRm : Tendsto r (𝓝[>] t) (𝓝 0) := hrAt ▸ hrc.continuousWithinAt
  have hBlim : Tendsto B (𝓝[>] t) (𝓝 (q t).im) := hBAt ▸ hBc.continuousWithinAt
  have hS : Tendsto (fun s => dist (Q s) (Q t) / (s-t)) (𝓝[>] t) (𝓝 ‖deriv Q t‖) := by
    have hFil : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun _ (hs : _ ∈ Ioi t) => by
      simpa only [mem_compl_iff,mem_singleton_iff] using hs.ne')
    apply ((hq.hasDerivAt.tendsto_slope.mono_left hFil).norm).congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [slope_def_module,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hs.le)),
      dist_eq_norm,div_eq_mul_inv,mul_comm]
  have hArcVal : dslope Real.arsinh 0 0 = 1 := by
    rw [dslope_same,(Real.hasDerivAt_arsinh 0).deriv]
    norm_num
  have hArc : Tendsto (fun s => dslope Real.arsinh 0 (r s)) (𝓝[>] t) (𝓝 1) :=
    hArcVal ▸ (continuousAt_dslope_same.mpr ((Real.hasDerivAt_arsinh 0).differentiableAt)).tendsto.comp hRm
  have hFactor := hArc.mul (hS.div hBlim (q t).im_pos.ne')
  rw [one_mul] at hFactor
  apply hFactor.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have htt : s-t ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hprod : r s * dslope Real.arsinh 0 (r s) = Real.arsinh (r s) := by
    simpa only [sub_zero,Real.arsinh_zero,smul_eq_mul] using sub_smul_dslope Real.arsinh 0 (r s)
  calc
    _ = 2 * (r s * dslope Real.arsinh 0 (r s)) / (s-t) := by
      change dslope Real.arsinh 0 (r s) * (dist (Q s) (Q t)/(s-t)/B s) = _
      dsimp only [r]
      field_simp [htt,(hB s).ne']
    _ = _ := by rw [hprod,UpperHalfPlane.dist_eq]

/-- The actual local quotient isometry preserves the speed of the same
unwrapped original lift, in any fixed Möbius frame. -/
theorem original_projected_curve_right_metric_speed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (q : ℝ → ℍ) (t : ℝ) (hq : DifferentiableAt ℝ (fun s => (q s : ℂ)) t) :
    let p (s : ℝ) := OrbitSurface.projection Γ (P • q s)
    Tendsto (fun s => dist (p s) (p t) / (s-t)) (𝓝[>] t)
      (𝓝 (‖deriv (fun s => (q s : ℂ)) t‖ / (q t).im)) := by
  let p (s : ℝ) := OrbitSurface.projection Γ (P • q s)
  have hQ : ContinuousAt q t := UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr hq.continuousAt
  have hC : ContinuousAt (fun s => P • q s) t := (isometry_smul ℍ P).continuous.continuousAt.comp hQ
  obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (P • q t)
  have hNear : ∀ᶠ s in 𝓝[>] t, P • q s ∈ ball (P • q t) r :=
    nhdsWithin_le_nhds (hC.eventually (Metric.ball_mem_nhds _ hr))
  change Tendsto (fun s => dist (p s) (p t) / (s-t)) _ _
  apply (upperHalfPlane_right_metric_speed q t hq).congr'
  filter_upwards [hNear] with s hs
  have he := hIso.dist_eq ⟨P • q s,hs⟩ ⟨P • q t,mem_ball_self hr⟩
  change dist (p s) (p t) = dist (P • q s) (P • q t) at he
  rw [he,(isometry_smul ℍ P).dist_eq]

end WP.Spectral.RelativeGeodesic
