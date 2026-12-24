import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelMean.Centered
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary true square-log endpoint integrability needed by the source
L2 check. No new classical analytic input or moment premise is introduced. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryLabelL2

lemma tendsto_self_mul_log_square :
    Tendsto (fun x : ℝ => x*(Real.log x)^2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1/2) (by norm_num)).pow 2
  simp only [zero_pow (by decide : 2≠0)] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he : (x^(1/2 : ℝ))^2=x := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
  rw [mul_pow,he]
  ring

lemma continuousOn_self_mul_log_square (b : ℝ) :
    ContinuousOn (fun x : ℝ => x*(Real.log x)^2) (Icc 0 b) := by
  have hz : ContinuousWithinAt (fun x : ℝ => x*(Real.log x)^2) (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (fun x : ℝ => x*(Real.log x)^2) (𝓝[>] (0 : ℝ)) (𝓝 (0*(Real.log 0)^2))
    simpa only [zero_mul] using tendsto_self_mul_log_square
  intro x hx
  by_cases hx0 : x=0
  · subst x
    exact hz.mono (fun _ hy => hy.1)
  · exact (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2)).continuousWithinAt

lemma log_square_intervalIntegrable (b : ℝ) (hb : 0≤b) :
    IntervalIntegrable (fun x : ℝ => (Real.log x)^2) volume 0 b := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g:=fun x : ℝ => x*(Real.log x)^2-2*(x*Real.log x)+2*x)
  · rw [uIcc_of_le hb]
    exact ((continuousOn_self_mul_log_square b).sub
      (Real.continuous_mul_log.continuousOn.const_mul 2)).add
      (continuous_id.continuousOn.const_mul 2)
  · intro x hx
    simp only [min_eq_left hb,max_eq_right hb] at hx
    have hlog := Real.hasDerivAt_log hx.1.ne'
    have hd := (((hasDerivAt_id x).mul (hlog.pow 2)).sub
      (((hasDerivAt_id x).mul hlog).const_mul 2)).add ((hasDerivAt_id x).const_mul 2)
    dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,id_eq] at hd
    convert hd using 1
    · funext y
      dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,id_eq]
    · field_simp [hx.1.ne']
      ring
  · intro x _
    exact sq_nonneg _

end WP.V5.Brownian.BC.StationaryLabelL2
