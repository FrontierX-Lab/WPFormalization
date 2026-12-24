import Papers.WP.Proof.HigherOrder.V5GaussianFoldUniqueness
import Papers.WP.Proof.Volumes.CriticalRelativeCoordinate

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- An actual regular X-inverse gives the unnormalized delta-squared angular
chart. Its parameters are analytic variables, not an interpolation in genus. -/
lemma gaussian_regular_fold_chart (Y0 : ℂ) (hδ : (y₀:ℂ)-Y0 ≠ 0) (hDX : deriv X Y0 ≠ 0) :
    ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q (Y0,0) ∧ q (Y0,0)=1 ∧
      (∀ᶠ Y : ℂ in 𝓝 Y0, q (Y,0)=1) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (Y0,0),
        X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
  have hX : AnalyticAt ℂ X Y0 := X_differentiable.analyticAt Y0
  let Xi := hX.hasStrictDerivAt.localInverse X (deriv X Y0) Y0 hDX
  have hXi : AnalyticAt ℂ Xi (X Y0) := hX.analyticAt_localInverse hDX
  have hleft : ∀ᶠ Y : ℂ in 𝓝 Y0, Xi (X Y)=Y := hX.hasStrictDerivAt.eventually_left_inverse hDX
  have hright : ∀ᶠ z : ℂ in 𝓝 (X Y0), X (Xi z)=z := hX.hasStrictDerivAt.eventually_right_inverse hDX
  let T : ℂ × ℂ → ℂ := fun v => X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2)
  have hT0 : T (Y0,0)=X Y0 := by simp only [T,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  have hTa : AnalyticAt ℂ T (Y0,0) := by
    have hXa : AnalyticAt ℂ (fun v : ℂ × ℂ => X v.1) (Y0,0) :=
      (X_differentiable.analyticAt Y0).comp (f := Prod.fst) (x := (Y0,(0:ℂ))) analyticAt_fst
    have hE : AnalyticAt ℂ (fun v : ℂ × ℂ => Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2)) (Y0,0) :=
      ((analyticAt_const.mul analyticAt_snd).mul ((analyticAt_const.sub analyticAt_fst).pow 2)).cexp
    exact hXa.mul hE
  have hXiT : AnalyticAt ℂ (fun v => Xi (T v)) (Y0,0) := hXi.comp_of_eq hTa hT0
  let q : ℂ × ℂ → ℂ := fun v => ((y₀:ℂ)-Xi (T v))/((y₀:ℂ)-v.1)
  have hqa : AnalyticAt ℂ q (Y0,0) :=
    (analyticAt_const.sub hXiT).div (analyticAt_const.sub analyticAt_fst) hδ
  have hden : ∀ᶠ Y : ℂ in 𝓝 Y0, (y₀:ℂ)-Y ≠ 0 :=
    (show ContinuousAt (fun Y : ℂ => (y₀:ℂ)-Y) Y0 by fun_prop).eventually_ne hδ
  have haxis : ∀ᶠ Y : ℂ in 𝓝 Y0, q (Y,0)=1 := by
    filter_upwards [hleft,hden] with Y hY hd
    dsimp only [q,T]
    simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one,hY,div_self hd]
  refine ⟨q,hqa,haxis.self_of_nhds,haxis,?_⟩
  have hTt : Tendsto T (𝓝 (Y0,0)) (𝓝 (X Y0)) := by simpa only [hT0] using hTa.continuousAt.tendsto
  have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (Y0,0)) (𝓝 Y0) := continuous_fst.continuousAt.tendsto
  filter_upwards [hTt.eventually hright,hfst.eventually hden] with v hv hd
  have hshift : (y₀:ℂ)-((y₀:ℂ)-v.1)*q v=Xi (T v) := by
    dsimp only [q]
    field_simp [hd]
    ring
  rw [hshift]
  exact hv

/-- The actual X critical fold supplies the endpoint chart with the SAME
unnormalized angular convention used in every regular chart. -/
lemma gaussian_critical_fold_chart :
    ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q ((y₀:ℂ),0) ∧ q ((y₀:ℂ),0)=1 ∧
      (∀ᶠ Y : ℂ in 𝓝 (y₀:ℂ), q (Y,0)=1) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 ((y₀:ℂ),0),
        X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  obtain ⟨qδ,hqδ,hqδ0,haxis,hfold⟩ := d.joint_relative_inverse (fun _ => 1) analyticAt_const
  let T : ℂ × ℂ → ℂ × ℂ := fun v => ((y₀:ℂ)-v.1,v.2)
  have hT0 : T ((y₀:ℂ),0)=(0,0) := by simp only [T,sub_self]
  have hTa : AnalyticAt ℂ T ((y₀:ℂ),0) := (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd
  let q : ℂ × ℂ → ℂ := fun v => qδ (T v)
  have hqa : AnalyticAt ℂ q ((y₀:ℂ),0) := hqδ.comp_of_eq hTa hT0
  have hmap : Tendsto (fun Y : ℂ => (y₀:ℂ)-Y) (𝓝 (y₀:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [sub_self] using (show ContinuousAt (fun Y : ℂ => (y₀:ℂ)-Y) (y₀:ℂ) by fun_prop).tendsto
  refine ⟨q,hqa,by simpa only [q,hT0] using hqδ0,?_,?_⟩
  · simpa only [q,T] using hmap.eventually haxis
  · have ht : Tendsto T (𝓝 ((y₀:ℂ),0)) (𝓝 ((0,0):ℂ × ℂ)) := by
      simpa only [hT0] using hTa.continuousAt.tendsto
    filter_upwards [ht.eventually hfold] with v hv
    simpa only [q,T,sub_sub_cancel,mul_one] using hv

lemma gaussian_fold_chart_product_of_germ (Y0 : ℂ) (q : ℂ × ℂ → ℂ)
    (hq : AnalyticAt ℂ q (Y0,0))
    (haxis : ∀ᶠ Y : ℂ in 𝓝 Y0, q (Y,0)=1)
    (hfold : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y0,0),
      X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2)) :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ q (Metric.ball Y0 r ×ˢ Metric.ball 0 r) ∧
      (∀ Y ∈ Metric.ball Y0 r, q (Y,0)=1) ∧
      ∀ Y ∈ Metric.ball Y0 r, ∀ u ∈ Metric.ball (0:ℂ) r,
        X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=X Y*Complex.exp (Complex.I*u*((y₀:ℂ)-Y)^2) := by
  have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (Y0,0)) (𝓝 Y0) := continuous_fst.continuousAt.tendsto
  have hgood : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y0,0), AnalyticAt ℂ q v ∧ q (v.1,0)=1 ∧
      X ((y₀:ℂ)-((y₀:ℂ)-v.1)*q v)=X v.1*Complex.exp (Complex.I*v.2*((y₀:ℂ)-v.1)^2) := by
    filter_upwards [hq.eventually_analyticAt,hfst.eventually haxis,hfold] with v ha hz hf
    exact ⟨ha,hz,hf⟩
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp hgood
  let r : ℝ := R/2
  have hr : 0 < r := by dsimp only [r];positivity
  have hrR : r < R := half_lt_self hR
  have hpoint (Y u : ℂ) (hY : Y ∈ Metric.ball Y0 r) (hu : u ∈ Metric.ball (0:ℂ) r) :=
    hball (y := (Y,u)) (by
      rw [Prod.dist_eq]
      exact max_lt (hY.trans hrR) (hu.trans hrR))
  refine ⟨r,hr,?_,?_,?_⟩
  · intro v hv
    exact (hpoint v.1 v.2 hv.1 hv.2).1
  · intro Y hY
    exact (hpoint Y 0 hY (Metric.mem_ball_self hr)).2.1
  · intro Y hY u hu
    exact (hpoint Y u hY hu).2.2

end WP.HigherOrder.V5
