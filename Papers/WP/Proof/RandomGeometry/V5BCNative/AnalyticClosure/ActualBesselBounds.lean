import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary
import Papers.WP.Proof.Analysis.ActionPositivity
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual global derivative and closed-interval bounds, proved from the literal
Bessel/X dictionary. No public analytic/finite wrapper or coefficient consumer
is imported. Compact/monotonicity proof steps reuse the reviewed HBoundary
argument in an independent objects-only owner to avoid a source cycle. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.AnalyticClosure
open WP WP.Analysis Set Filter
open WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma actual_Fcrit_continuous : Continuous Fcrit := by
  rw [←show WP.V5.BC.criticalF=Fcrit from funext criticalF_eq_native]
  exact WP.V5.BC.continuous_criticalF

lemma actual_H_continuous : Continuous H := by
  rw [←show WP.V5.BC.criticalH=H from funext criticalH_eq_native]
  exact WP.V5.BC.continuous_criticalH

lemma actual_H_pi_zero : H Real.pi=0 := by
  rw [←criticalH_eq_native]
  exact WP.V5.BC.criticalH_pi

lemma actual_H_hasDerivAt (θ:ℝ) : HasDerivAt H (-2*θ*Fcrit θ) θ := by
  have hq:HasDerivAt (fun t:ℝ=>t^2*WP.V5.BC.criticalZ) (2*θ*WP.V5.BC.criticalZ) θ := by
    convert ((hasDerivAt_id θ).pow 2).mul_const WP.V5.BC.criticalZ using 1
    · rfl
    · dsimp
      ring
  have h:=(WP.a_hasDerivAt (θ^2*WP.V5.BC.criticalZ)).comp θ hq
  rw [←show WP.V5.BC.criticalH=H from funext criticalH_eq_native,←criticalF_eq_native θ]
  change HasDerivAt (fun t:ℝ=>WP.a (t^2*WP.V5.BC.criticalZ))
    (-2*θ*(-WP.V5.BC.criticalZ*(iteratedDeriv 2 WP.X ((θ^2*WP.V5.BC.criticalZ:ℝ):ℂ)).re)) θ
  convert h using 1
  · rfl
  · ring

lemma actual_critical_function_bounds_closed : ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ θ ∈ Icc 0 Real.pi,c≤Fcrit θ ∧ Fcrit θ≤C := by
  have hne:(Icc (0:ℝ) Real.pi).Nonempty:=⟨0,by simp [Real.pi_pos.le]⟩
  obtain ⟨a,ha,hmin⟩:=isCompact_Icc.exists_isMinOn hne actual_Fcrit_continuous.continuousOn
  obtain ⟨b,hb,hmax⟩:=isCompact_Icc.exists_isMaxOn hne actual_Fcrit_continuous.continuousOn
  exact ⟨Fcrit a,Fcrit b,criticalF_native_pos a ha,criticalF_native_pos b hb,
    fun θ hθ=>⟨hmin hθ,hmax hθ⟩⟩

theorem actual_critical_function_bounds : ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ θ ∈ Ico 0 Real.pi,c≤Fcrit θ ∧ Fcrit θ≤C := by
  obtain ⟨c,C,hc,hC,hbound⟩:=actual_critical_function_bounds_closed
  exact ⟨c,C,hc,hC,fun θ hθ=>hbound θ ⟨hθ.1,hθ.2.le⟩⟩

lemma actual_H_add_square_hasDerivAt (c θ:ℝ) :
    HasDerivAt (fun t:ℝ=>H t+c*t^2) (2*θ*(c-Fcrit θ)) θ := by
  convert (actual_H_hasDerivAt θ).add (((hasDerivAt_id θ).pow 2).const_mul c) using 1
  · funext t
    rfl
  · dsimp
    ring

lemma actual_H_lower_quadratic (c:ℝ) (hc:∀θ ∈ Icc 0 Real.pi,c≤Fcrit θ)
    (θ:ℝ) (hθ:θ ∈ Icc 0 Real.pi) : c*(Real.pi^2-θ^2)≤H θ := by
  have hanti:AntitoneOn (fun t:ℝ=>H t+c*t^2) (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
    · exact actual_H_continuous.continuousOn.add (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro t ht
      exact (actual_H_add_square_hasDerivAt c t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':t ∈ Icc (0:ℝ) Real.pi:=interior_subset ht
      rw [(actual_H_add_square_hasDerivAt c t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht'.1) (sub_nonpos.mpr (hc t ht'))
  have h:=hanti hθ (by simp [Real.pi_pos.le]) hθ.2
  dsimp only at h
  rw [actual_H_pi_zero] at h
  nlinarith

lemma actual_H_upper_quadratic (C:ℝ) (hC:∀θ ∈ Icc 0 Real.pi,Fcrit θ≤C)
    (θ:ℝ) (hθ:θ ∈ Icc 0 Real.pi) : H θ≤C*(Real.pi^2-θ^2) := by
  have hmono:MonotoneOn (fun t:ℝ=>H t+C*t^2) (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    · exact actual_H_continuous.continuousOn.add (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro t ht
      exact (actual_H_add_square_hasDerivAt C t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':t ∈ Icc (0:ℝ) Real.pi:=interior_subset ht
      rw [(actual_H_add_square_hasDerivAt C t).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) ht'.1) (sub_nonneg.mpr (hC t ht'))
  have h:=hmono hθ (by simp [Real.pi_pos.le]) hθ.2
  dsimp only at h
  rw [actual_H_pi_zero] at h
  nlinarith

lemma actual_H_linear_boundary_bounds_closed : ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ θ ∈ Icc 0 Real.pi,c*(Real.pi-θ)≤H θ ∧ H θ≤C*(Real.pi-θ) := by
  obtain ⟨c,C,hc,hC,hbound⟩:=actual_critical_function_bounds_closed
  refine ⟨c*Real.pi,2*C*Real.pi,mul_pos hc Real.pi_pos,by positivity,?_⟩
  intro θ hθ
  have hlo:=actual_H_lower_quadratic c (fun t ht=>(hbound t ht).1) θ hθ
  have hup:=actual_H_upper_quadratic C (fun t ht=>(hbound t ht).2) θ hθ
  have hdiff:0≤Real.pi-θ:=sub_nonneg.mpr hθ.2
  constructor <;> nlinarith [mul_nonneg hc.le (mul_nonneg hθ.1 hdiff),mul_nonneg hC.le (mul_nonneg hdiff hdiff)]

lemma actual_reflected_H_deriv_bounds_closed : ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ b ∈ Icc 0 Real.pi,c*(Real.pi-b)≤|deriv H (Real.pi-b)| ∧
      |deriv H (Real.pi-b)|≤C*(Real.pi-b) := by
  obtain ⟨c,C,hc,hC,hbound⟩:=actual_critical_function_bounds_closed
  refine ⟨2*c,2*C,by positivity,by positivity,?_⟩
  intro b hb
  have ht:Real.pi-b ∈ Icc (0:ℝ) Real.pi:=⟨sub_nonneg.mpr hb.2,by linarith [hb.1]⟩
  have hF:0≤Fcrit (Real.pi-b):=(criticalF_native_pos _ ht).le
  rw [(actual_H_hasDerivAt (Real.pi-b)).deriv,abs_of_nonpos (by nlinarith [ht.1,hF])]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hbound _ ht).1 ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left (hbound _ ht).2 ht.1]

end WP.V5.Brownian.AnalyticClosure
