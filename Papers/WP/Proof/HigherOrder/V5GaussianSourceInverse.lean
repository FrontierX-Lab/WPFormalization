import Papers.WP.Proof.HigherOrder.V5GaussianSourceActionGerm

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_X_inverse_germ_unique (Y : ℂ) (f g : ℂ → ℂ)
    (hDX : deriv X Y ≠ 0) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0=Y) (hg0 : g 0=Y)
    (he : ∀ᶠ u : ℂ in 𝓝 0, X (f u)=X (g u)) : f =ᶠ[𝓝 0] g := by
  have hX : AnalyticAt ℂ X Y := X_differentiable.analyticAt Y
  let Xi := hX.hasStrictDerivAt.localInverse X (deriv X Y) Y hDX
  have hleft : ∀ᶠ Z : ℂ in 𝓝 Y, Xi (X Z)=Z := hX.hasStrictDerivAt.eventually_left_inverse hDX
  have hft : Tendsto f (𝓝 0) (𝓝 Y) := by simpa only [hf0] using hf.continuousAt.tendsto
  have hgt : Tendsto g (𝓝 0) (𝓝 Y) := by simpa only [hg0] using hg.continuousAt.tendsto
  filter_upwards [hft.eventually hleft,hgt.eventually hleft,he] with u hf hg he
  exact hf.symm.trans ((congrArg Xi he).trans hg)

/-- The actual folded X-inverse is the same analytic branch as the original
source inverse on the entire common angle disk. -/
lemma actual_fold_source_inverse_on_ball {d : ℝ} (F : ActualGaussianUnits d)
    (U : Set ℂ) (Yc : ℂ → ℂ) (hYc : AnalyticOnNhd ℂ Yc U)
    (hYcinv : ∀ z ∈ U, X (Yc z)=z)
    (hYcphys : ∀ x ∈ Ico (0:ℝ) xCritical, Yc (x:ℂ)=(inverseY x:ℂ))
    (Y : ℝ) (hY : Y ∈ Ioo (0:ℝ) y₀) (r : ℝ) (hr : 0 < r)
    (q : ℂ × ℂ → ℂ) (hq : AnalyticOnNhd ℂ (fun u : ℂ => q (Y,u)) (Metric.ball 0 r))
    (hq0 : q (Y,0)=1)
    (hfold : ∀ u ∈ Metric.ball (0:ℂ) r,
      X ((y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u))=
        X Y*Complex.exp (Complex.I*u*F.inverseVariance Y))
    (hzU : ∀ u ∈ Metric.ball (0:ℂ) r,
      (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y) ∈ U) :
    ∀ u ∈ Metric.ball (0:ℂ) r,
      (y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u)=
        Yc ((XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y)) := by
  let z : ℂ → ℂ := fun u => (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y)
  let f : ℂ → ℂ := fun u => (y₀:ℂ)-((y₀:ℂ)-(Y:ℂ))*q (Y,u)
  let g : ℂ → ℂ := fun u => Yc (z u)
  have hza (u : ℂ) : AnalyticAt ℂ z u :=
    analyticAt_const.mul (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) :=
    fun u hu => analyticAt_const.sub (analyticAt_const.mul (hq u hu))
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 r) :=
    fun u hu => (hYc (z u) (hzU u hu)).comp (f := z) (x := u) (hza u)
  have h0 : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hf0 : f 0=(Y:ℂ) := by dsimp only [f];rw [hq0,mul_one];ring
  have hxY : XR Y ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior Y ⟨hY.1.le,hY.2⟩,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have hg0 : g 0=(Y:ℂ) := by
    dsimp only [g,z]
    simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one]
    rw [hYcphys _ hxY,inverseY_eq_of_root _ Y hY.2.le rfl]
  have hDX : deriv X (Y:ℂ) ≠ 0 := by
    rw [derivX_ofReal]
    exact_mod_cast (a_pos Y ⟨hY.1.le,hY.2⟩).ne'
  have hball : ∀ᶠ u : ℂ in 𝓝 0, u ∈ Metric.ball (0:ℂ) r := Metric.ball_mem_nhds 0 hr
  have he := gaussian_X_inverse_germ_unique Y f g hDX (hf 0 h0) (hg 0 h0) hf0 hg0 (by
    filter_upwards [hball] with u hu
    change X (f u)=X (Yc (z u))
    rw [hYcinv (z u) (hzU u hu)]
    simpa only [f,z,X_eq_ofReal_XR] using hfold u hu)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0:ℂ) r).isPreconnected h0 he

lemma actual_phase_action_difference {d : ℝ} (F : ActualGaussianUnits d)
    (q : ℂ × ℂ → ℂ) (Y u : ℂ) (hδ : (y₀:ℂ)-Y ≠ 0) :
    F.phase q (Y,u)=F.actionDifference Y ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))-
      Complex.I*u*F.mean Y := by
  have hquot : ((y₀:ℂ)-((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u)))/((y₀:ℂ)-Y)=q (Y,u) := by
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hδ]
  dsimp only [ActualGaussianUnits.phase,ActualGaussianUnits.actionDifference]
  rw [hquot,sub_sub_cancel]
  ring

end WP.HigherOrder.V5
