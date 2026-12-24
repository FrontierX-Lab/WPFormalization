import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledPullback

/-! The original H1 derivatives see a face's local modified-metric
Lipschitz constant. The ratio is the exact constructed conformal one. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance filledFaceDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance filledFaceFree : IsCancelSMul C.lift.group ℍ := C.free

/-- For the existing filled metric, a local Lipschitz bound on a face
gives the precise slope control upstairs in the original coordinate.
No ordinary differentiability across an interface is assumed. -/
theorem original_lift_lineDeriv_le_on_filled_face (root : FilledPoint C.lift.group)
    (F : (sourcePointed C root).Carrier → ℝ) (K : NNReal)
    (U : Set (sourcePointed C root).Carrier)
    (hU : let X := sourcePointed C root; letI : MetricSpace X := X.metric; IsOpen U)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzOnWith K F U)
    (z : ℍ) (hz : oldProjection C (z:ℂ) ∈ U) (v : Plane) :
    let g := originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q))
    |lineDeriv ℝ g (z.re,z.im) v| ≤
      (K:ℝ)*Real.sqrt (oldWeight C (z:ℂ))*‖Complex.equivRealProdCLM.symm v‖ := by
  let X := sourcePointed C root
  let M := sourceGeometry C root
  let : MetricSpace X := X.metric
  let e := Complex.equivRealProdCLM.symm
  let p : Plane := (z.re,z.im)
  let g := originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q))
  let b (t : ℝ) : ℂ := (z:ℂ)+t • e v
  let a (t : ℝ) : ℝ := g (p+t • v)
  change |deriv a 0| ≤ _
  by_cases ha : DifferentiableAt ℝ a 0
  swap
  · rw [deriv_zero_of_not_differentiableAt ha,abs_zero]
    positivity
  have hProj : ContinuousAt (oldProjection C : ℂ → X) (z:ℂ) :=
    (oldProjection_analyticAt C (z:ℂ) z.im_pos).continuousAt
  have hMem := hProj.eventually ((show IsOpen U from hU).mem_nhds hz)
  have hE : e p = (z:ℂ) := rfl
  have hLift (t : ℝ) (ht : 0 < (b t).im) : a t = F (oldProjection C (b t)) := by
    have hb : b t = e (p+t • v) := by simp only [b,map_add,map_smul,hE]
    have him : 0 < (p+t • v).2 := by rwa [hb] at ht
    unfold a g originalRealLift oldProjection
    rw [dite_eq_left him,hb,UpperHalfPlane.ofComplex_apply_of_im_pos him]
    rfl
  have hb0 : b 0 = (z:ℂ) := by simp [b]
  have hbCont : Continuous b := by dsimp [b]; fun_prop
  have hCo : ContinuousAt (oldWeight C) (z:ℂ) := (oldWeight_smoothAt C _ z.im_pos).continuousAt
  have hBound (ε : ℝ) (hε : 0 < ε) :
      |deriv a 0| ≤ (K:ℝ)*Real.sqrt (oldWeight C (z:ℂ)+ε)*‖e v‖ := by
    let U₀ : Set ℂ := {w | 0 < w.im ∧ oldWeight C w < oldWeight C (z:ℂ)+ε ∧ oldProjection C w ∈ U}
    have hNear : U₀ ∈ 𝓝 (z:ℂ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos,
        hCo.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), hMem] with w hw hW hUw
      exact ⟨hw,hW,hUw⟩
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hNear
    let r₀ := r/2
    have hr₀ : 0 < r₀ := half_pos hr
    have hInside (w : ℂ) (hw : ‖w-(z:ℂ)‖ ≤ r₀) : w ∈ U₀ :=
      hrU (by simpa only [mem_ball,dist_eq_norm] using hw.trans_lt (half_lt_self hr))
    have hNorm : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), ‖b t-(z:ℂ)‖ ≤ r₀ := by
      apply eventually_nhdsWithin_of_eventually_nhds
      have hbb : ball (z:ℂ) r₀ ∈ 𝓝 (b 0) := by rw [hb0]; exact Metric.ball_mem_nhds _ hr₀
      have hB := (hbCont.continuousAt (x:=0)).eventually hbb
      filter_upwards [hB] with t ht
      rw [←dist_eq_norm]
      exact (show dist (b t) (z:ℂ) < r₀ from ht).le
    have hL (t : ℝ) (ht : ‖b t-(z:ℂ)‖ ≤ r₀) :
        |a t-a 0| ≤ ((K:ℝ)*Real.sqrt (oldWeight C (z:ℂ)+ε)*‖e v‖)*|t| := by
      have hw := hInside (b t) ht
      have hL := hF.dist_le_mul (x:=oldProjection C (b t)) hw.2.2
        (y:=oldProjection C (z:ℂ)) hz
      rw [←hLift t hw.1,←hb0,←hLift 0 (by rw [hb0]; exact z.im_pos),Real.dist_eq] at hL
      rw [hb0] at hL
      have hD := old_projection_straight_bound C (z:ℂ) (b t) r₀ (oldWeight C (z:ℂ)+ε)
        (fun w hw => (hInside _ hw).1) (fun w hw => (hInside _ hw).2.1.le) ht
      rw [←M.metric_eq] at hD
      have hD' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hD
      rw [dist_comm] at hD'
      have hl := hL.trans (mul_le_mul_of_nonneg_left hD' K.2)
      have hn : ‖b t-(z:ℂ)‖ = |t| * ‖e v‖ := by
        rw [show b t-(z:ℂ)=t • e v by simp only [b,add_sub_cancel_left],norm_smul,Real.norm_eq_abs]
      rw [hn] at hl
      exact hl.trans_eq (by ring)
    apply le_of_tendsto ha.hasDerivAt.tendsto_slope_zero.abs
    filter_upwards [hNorm,self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    simp only [smul_eq_mul,abs_mul,zero_add,abs_inv]
    let c := (K:ℝ)*Real.sqrt (oldWeight C (z:ℂ)+ε)*‖e v‖
    calc
      _ ≤ |t|⁻¹*(c*|t|) := mul_le_mul_of_nonneg_left (hL t ht) (inv_nonneg.mpr (abs_nonneg _))
      _ = c*(|t|⁻¹*|t|) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht0'),mul_one]
  have hcont : Continuous (fun ε : ℝ => (K:ℝ)*Real.sqrt (oldWeight C (z:ℂ)+ε)*‖e v‖) := by
    fun_prop
  have hl : Tendsto (fun ε : ℝ => (K:ℝ)*Real.sqrt (oldWeight C (z:ℂ)+ε)*‖e v‖)
      (𝓝[>] (0:ℝ)) (𝓝 ((K:ℝ)*Real.sqrt (oldWeight C (z:ℂ))*‖e v‖)) := by
    have hh := hcont.continuousAt.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
    unfold ContinuousWithinAt at hh
    simpa only [add_zero] using hh
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl (mem_of_superset self_mem_nhdsWithin
    (fun ε hε => hBound ε hε))

end WP.V5.Spectral.PlanarCutoffs
