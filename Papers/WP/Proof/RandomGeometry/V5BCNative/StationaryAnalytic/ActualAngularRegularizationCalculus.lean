import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod


/-! Smooth regularization of the original cotangent test and its
log-sine primitive, retaining reflection about the original half angle. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.StationaryAnalytic

/-- The original log-sine primitive, with positive regularization at
the endpoints and its value fixed at the original half angle. -/
def actualRegularizedLogSine (ε θ : ℝ) : ℝ :=
  Real.log (Real.sin θ ^ 2 + ε) / 2 - Real.log (1+ε) / 2

/-- Smooth antisymmetric approximation to the actual cotangent reward. -/
def actualRegularizedCotangent (ε θ : ℝ) : ℝ :=
  Real.sin θ * Real.cos θ / (Real.sin θ ^ 2 + ε)

theorem actualRegularizedLogSine_reflect (ε θ : ℝ) :
    actualRegularizedLogSine ε (Real.pi-θ) = actualRegularizedLogSine ε θ := by
  simp only [actualRegularizedLogSine, Real.sin_pi_sub]

theorem actualRegularizedCotangent_reflect (ε θ : ℝ) :
    actualRegularizedCotangent ε (Real.pi-θ) = -actualRegularizedCotangent ε θ := by
  rw [actualRegularizedCotangent, Real.sin_pi_sub, Real.cos_pi_sub]
  rw [mul_neg, neg_div, actualRegularizedCotangent]

theorem actualRegularizedCotangent_eq_mul (ε θ : ℝ) :
    actualRegularizedCotangent ε θ =
      (Real.sin θ ^ 2 / (Real.sin θ ^ 2 + ε)) * Real.cot θ := by
  rw [actualRegularizedCotangent, Real.cot_eq_cos_div_sin]
  by_cases h : Real.sin θ = 0
  · simp [h]
  · have he : Real.sin θ ^ 2 + ε = 0 ∨ Real.sin θ ^ 2 + ε ≠ 0 := eq_or_ne _ _
    rcases he with he | he
    · simp [he]
    · field_simp [h,he]

theorem continuous_actualRegularizedCotangent {ε : ℝ} (hε : 0 < ε) :
    Continuous (actualRegularizedCotangent ε) := by
  unfold actualRegularizedCotangent
  refine (Real.continuous_sin.mul Real.continuous_cos).div
    ((Real.continuous_sin.pow 2).add continuous_const) ?_
  exact fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'

/-- The derivative of the smooth original cotangent approximation. -/
def actualRegularizedCotangentDeriv (ε θ : ℝ) : ℝ :=
  ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (Real.sin θ ^ 2 + ε) -
    (Real.sin θ * Real.cos θ) * (2*Real.sin θ*Real.cos θ)) /
      (Real.sin θ ^ 2 + ε)^2

theorem hasDerivAt_actualRegularizedCotangent {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    HasDerivAt (actualRegularizedCotangent ε) (actualRegularizedCotangentDeriv ε θ) θ := by
  have h₁ := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  have h₂ := ((Real.hasDerivAt_sin θ).pow 2).add_const ε
  have hPos : 0 < Real.sin θ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  convert h₁.div h₂ hPos.ne' using 1
  · rfl
  · unfold actualRegularizedCotangentDeriv
    norm_num only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    congr 1
    ring

theorem continuous_actualRegularizedCotangentDeriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (actualRegularizedCotangentDeriv ε) := by
  unfold actualRegularizedCotangentDeriv
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun _ => pow_ne_zero _ (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'

theorem hasDerivAt_actualRegularizedLogSine {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    HasDerivAt (actualRegularizedLogSine ε) (actualRegularizedCotangent ε θ) θ := by
  have hPos : 0 < Real.sin θ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hBase := ((Real.hasDerivAt_sin θ).pow 2).add_const ε
  have hLog := (Real.hasDerivAt_log hPos.ne').comp θ hBase
  have h := (hLog.div_const 2).sub_const (Real.log (1+ε)/2)
  convert h using 1
  · rfl
  · unfold actualRegularizedCotangent
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,div_eq_mul_inv]
    ring

theorem actualRegularizedLogSine_nonpos {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    actualRegularizedLogSine ε θ ≤ 0 := by
  unfold actualRegularizedLogSine
  have hSin : Real.sin θ ^ 2 ≤ 1 := by
    have ha : |Real.sin θ| ≤ |(1 : ℝ)| := by rw [abs_one]; exact Real.abs_sin_le_one θ
    simpa only [one_pow] using sq_le_sq.mpr ha
  have hAdd : Real.sin θ ^ 2 + ε ≤ 1 + ε := by gcongr
  have h := Real.log_le_log (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hAdd
  linarith

theorem actualRegularizedLogSine_abs_le_original {ε θ : ℝ} (hε : 0 < ε)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    |actualRegularizedLogSine ε θ| ≤ |Real.log (Real.sin θ)| := by
  have hSin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hBound : Real.sin θ ^ 2 ≤ 1 := by
    have ha : |Real.sin θ| ≤ |(1 : ℝ)| := by rw [abs_one]; exact Real.abs_sin_le_one θ
    simpa only [one_pow] using sq_le_sq.mpr ha
  have hd : 0 < 1+ε := by positivity
  have hRatio : Real.sin θ ^ 2 ≤ (Real.sin θ ^ 2 + ε)/(1+ε) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBound) hε.le]
  have hLog := Real.log_le_log (sq_pos_of_pos hSin) hRatio
  rw [Real.log_div (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne' hd.ne',
    Real.log_pow] at hLog
  rw [abs_of_nonpos (actualRegularizedLogSine_nonpos hε θ),
    abs_of_nonpos (Real.log_nonpos hSin.le (Real.sin_le_one _))]
  unfold actualRegularizedLogSine
  norm_num at hLog
  linarith only [hLog]

theorem actualRegularizedLogSine_tendsto_original {ι : Type*} {l : Filter ι} (e : ι → ℝ)
    (he : Tendsto e l (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Tendsto (fun n => actualRegularizedLogSine (e n) θ) l (𝓝 (Real.log (Real.sin θ))) := by
  have hSin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hNum : Tendsto (fun n => Real.sin θ ^ 2 + e n) l (𝓝 (Real.sin θ ^ 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := Real.sin θ ^ 2)).add he
  have hDen : Tendsto (fun n => 1 + e n) l (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add he
  have hLog := ((Real.continuousAt_log (sq_pos_of_pos hSin).ne').tendsto.comp hNum).div_const 2
  have hLog' := ((Real.continuousAt_log one_ne_zero).tendsto.comp hDen).div_const 2
  have hFinal := hLog.sub hLog'
  rw [Real.log_one, zero_div, sub_zero, Real.log_pow] at hFinal
  simpa only [actualRegularizedLogSine, Function.comp_apply, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hFinal

end WP.V5.Brownian.StationaryAnalytic

/-! Differentiate an oriented real convolution on its original
variable interval. The endpoint contribution is retained explicitly. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped Topology

namespace WP.V5.Brownian.StationaryAnalytic

private theorem real_compact_parameter_integral (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ z t : ℝ, HasDerivAt (fun w => F w t) (F' z t) z)
    (a b z : ℝ) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, F' z t) z := by
  have hSlice (w : ℝ) : Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have hSlice' (w : ℝ) : Continuous (F' w) := hF'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_uIcc : IsCompact (uIcc a b))).bddAbove_image hF'.norm.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (ball_mem_nhds z zero_lt_one)
    ?_ ((hSlice z).intervalIntegrable a b) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards with w
    exact (hSlice w).aestronglyMeasurable
  · exact (hSlice' z).aestronglyMeasurable
  · filter_upwards with t ht w hw
    exact hC ⟨(w,t), ⟨ball_subset_closedBall hw, uIoc_subset_uIcc ht⟩, rfl⟩
  · filter_upwards with t _ w _
    exact hd w t

/-- The derivative in the first factor and the upper endpoint give
the derivative of the actual oriented interval convolution. -/
theorem actual_intervalConvolution_hasDerivAt_first {a b a' b' : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (ha' : Continuous a') (hb' : Continuous b')
    (hA : ∀ x, HasDerivAt a (a' x) x) (hB : ∀ x, HasDerivAt b (b' x) x) (t : ℝ) :
    HasDerivAt (fun s => ∫ u in 0..s, a (s-u) * b u)
      (a 0 * b t + ∫ u in 0..t, a' (t-u) * b u) t := by
  let F (s u : ℝ) := a ((1-u)*s) * b (u*s)
  let D (s u : ℝ) :=
    (1-u)*a' ((1-u)*s)*b (u*s) + a ((1-u)*s)*u*b' (u*s)
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by dsimp [F]; fun_prop
  have hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by dsimp [D]; fun_prop
  have hPart (s u : ℝ) : HasDerivAt (F · u) (D s u) s := by
    have hL := (hA ((1-u)*s)).comp s ((hasDerivAt_id s).const_mul (1-u))
    have hR := (hB (u*s)).comp s ((hasDerivAt_id s).const_mul u)
    have h := hL.mul hR
    change HasDerivAt (fun v => a ((1-u)*v)*b (u*v))
      (a' ((1-u)*s)*((1-u)*1)*b (u*s) + a ((1-u)*s)*(b' (u*s)*(u*1))) s at h
    convert h using 1
    unfold D
    ring
  have hParam := real_compact_parameter_integral F D hF hD hPart 0 1 t
  have hScaled := (hasDerivAt_id t).mul hParam
  have hRead (g : ℝ → ℝ) (s : ℝ) :
      s * (∫ u in 0..1, g (u*s)) = ∫ u in 0..s, g u := by
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) g s)
  have hPath (s : ℝ) : s*(∫ u in 0..1, F s u) = ∫ u in 0..s, a (s-u)*b u := by
    have hF' : (fun u => F s u) = fun u => a (s-u*s)*b (u*s) := by
      funext u
      unfold F
      rw [sub_mul, one_mul]
    rw [hF', hRead (fun u => a (s-u)*b u) s]
  have hFun : (fun s => id s * ∫ u in 0..1, F s u) =
      fun s => ∫ u in 0..s, a (s-u)*b u := funext hPath
  change HasDerivAt (fun s => id s * ∫ u in 0..1, F s u) _ t at hScaled
  rw [hFun] at hScaled
  let G (u : ℝ) :=
    F t u + u * ((-t)*a' ((1-u)*t)*b (u*t) + a ((1-u)*t)*t*b' (u*t))
  let I (u : ℝ) := a' ((1-u)*t)*b (u*t)
  have hG (u : ℝ) : HasDerivAt (fun v => v * F t v) (G u) u := by
    have hArgL : HasDerivAt (fun x : ℝ => (1-x)*t) (-t) u := by
      convert (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const t) using 1
      · rfl
      · ring
    have hArgR : HasDerivAt (fun x : ℝ => x*t) t u := by
      convert (hasDerivAt_id u).mul_const t using 1
      · rfl
      · ring
    have hL := (hA ((1-u)*t)).comp u hArgL
    have hR := (hB (u*t)).comp u hArgR
    have hh' := (hasDerivAt_id u).mul (hL.mul hR)
    change HasDerivAt (fun v => v*(a ((1-v)*t)*b (v*t)))
      (1*(a ((1-u)*t)*b (u*t)) +
        u*((a' ((1-u)*t)*(-t))*b (u*t) + a ((1-u)*t)*(b' (u*t)*t))) u at hh'
    convert hh' using 1
    unfold G F
    ring
  have hFi : IntervalIntegrable (F t) volume 0 1 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hDi : IntervalIntegrable (D t) volume 0 1 :=
    (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hGi : IntervalIntegrable G volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [G, F]
    fun_prop
  have hIi : IntervalIntegrable I volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [I]
    fun_prop
  have hEndpoint : (∫ u in 0..1, G u) = a 0*b t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG u) hGi]
    simp only [F, sub_self, zero_mul, one_mul, sub_zero]
  have hIntegrands : (fun u => F t u + t*D t u) = fun u => G u + t*I u := by
    funext u
    dsimp [G,D,I]
    ring
  have hReadI : t*(∫ u in 0..1, I u) = ∫ u in 0..t, a' (t-u)*b u := by
    unfold I
    simp_rw [sub_mul, one_mul]
    exact hRead (fun u => a' (t-u)*b u) t
  have hValue : (∫ u in 0..1, F t u) + t*(∫ u in 0..1, D t u) =
      a 0*b t + ∫ u in 0..t, a' (t-u)*b u := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hFi (hDi.const_mul t),
      hIntegrands, intervalIntegral.integral_add hGi (hIi.const_mul t),
      intervalIntegral.integral_const_mul, hEndpoint, hReadI]
  simpa only [one_mul, id_eq, hValue] using hScaled

end WP.V5.Brownian.StationaryAnalytic

/-! Exchange the actual triangular angular integrals and preserve their
original finite endpoints. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter

namespace WP.V5.Brownian.StationaryAnalytic

/-- Change the order of integration on the closed triangular domain
with endpoints `0` and `t`. -/
theorem actual_intervalIntegral_triangle_swap (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, ∫ y in x..t, f x y) = ∫ y in 0..t, ∫ x in 0..y, f x y := by
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let G : ℝ × ℝ → ℝ := S.indicator (fun q => f q.1 q.2)
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (fun q : ℝ × ℝ => f q.1 q.2) (μ.prod μ) := by
    change Integrable (fun q : ℝ × ℝ => f q.1 q.2)
      (((volume : Measure ℝ).restrict (Icc 0 t)).prod ((volume : Measure ℝ).restrict (Icc 0 t)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hG : Integrable G (μ.prod μ) := hF.indicator hS
  have hLeft : (∫ x, ∫ y, G (x,y) ∂μ ∂μ) = ∫ x in 0..t, ∫ y in x..t, f x y := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))] with x hx
    have hEq : (fun y => G (x,y)) = (Ici x).indicator (f x) := rfl
    have hInter : Ici x ∩ Icc 0 t = Icc x t := by
      ext y
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
    rw [hEq, integral_indicator measurableSet_Ici, show μ = volume.restrict (Icc 0 t) from rfl,
      Measure.restrict_restrict measurableSet_Ici, hInter,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
  have hRight : (∫ y, ∫ x, G (x,y) ∂μ ∂μ) = ∫ y in 0..t, ∫ x in 0..y, f x y := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))] with y hy
    have hEq : (fun x => G (x,y)) = (Iic y).indicator (fun x => f x y) := rfl
    have hInter : Iic y ∩ Icc 0 t = Icc 0 y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hy.2⟩⟩
    rw [hEq, integral_indicator measurableSet_Iic, show μ = volume.restrict (Icc 0 t) from rfl,
      Measure.restrict_restrict measurableSet_Iic, hInter,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1]
  exact hLeft.symm.trans ((integral_integral_swap (f := fun x y => G (x,y)) hG).trans hRight)

/-- Associativity of the finite real interval convolution at the
original nonnegative angle. -/
theorem actual_intervalConvolution_assoc {a b c : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, (∫ u in 0..t-x, a (t-x-u)*b u)*c x) =
      ∫ y in 0..t, a (t-y)*(∫ x in 0..y, b (y-x)*c x) := by
  let F (x y : ℝ) := a (t-y)*b (y-x)*c x
  have hF : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by dsimp [F]; fun_prop
  calc
    _ = ∫ x in 0..t, ∫ y in x..t, F x y := by
      apply intervalIntegral.integral_congr
      intro x _
      change (∫ u in 0..t-x, a (t-x-u)*b u)*c x = ∫ y in x..t, F x y
      rw [← intervalIntegral.integral_mul_const]
      have h := intervalIntegral.integral_comp_add_right (F x) x (a := 0) (b := t-x)
      rw [zero_add, sub_add_cancel] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [F]
      rw [show t-(u+x) = t-x-u by ring, add_sub_cancel_right]
    _ = ∫ y in 0..t, ∫ x in 0..y, F x y := actual_intervalIntegral_triangle_swap F hF ht
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro y _
      change (∫ x in 0..y, F x y) = a (t-y)*(∫ x in 0..y, b (y-x)*c x)
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [F]
      rw [mul_assoc]

end WP.V5.Brownian.StationaryAnalytic

/-! Integration by parts for the original angular corrector's first and
second conditional moment identities. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.StationaryAnalytic

/-- The first two centered integral identities for the angular correction.
The terms involving the harmonic reward are integrated at the same two
endpoints as the transition density. -/
theorem angularCorrector_interval_moments {x p : ℝ} (hxp : x ≤ p)
    {H H' G G' L L' : ℝ → ℝ}
    (hH : ∀ s ∈ Icc x p, HasDerivAt H (H' s) s)
    (hG : ∀ s ∈ Icc x p, HasDerivAt G (G' s) s)
    (hL : ∀ s ∈ Icc x p, HasDerivAt L (L' s) s)
    (hH' : ContinuousOn H' (Icc x p)) (hG' : ContinuousOn G' (Icc x p))
    (hL' : ContinuousOn L' (Icc x p)) (hHp : H p = 0) (hGp : G p = 0) :
    ((∫ s in x..p, -(H' s)*(L s-L x) + (-G' s-H s*L' s)) = G x) ∧
    ((∫ s in x..p, -(H' s)*(L s-L x)^2 + 2*(L s-L x)*(-G' s-H s*L' s)) =
      2 * ∫ s in x..p, G s*L' s) := by
  let A : ℝ → ℝ := fun s => L s-L x
  have hA (s : ℝ) (hs : s ∈ Icc x p) : HasDerivAt A (L' s) s := (hL s hs).sub_const _
  have hHc : ContinuousOn H (Icc x p) := fun s hs => (hH s hs).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc x p) := fun s hs => (hG s hs).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc x p) := fun s hs => (hA s hs).continuousAt.continuousWithinAt
  have hAx : A x = 0 := sub_self _
  let U : ℝ → ℝ := fun s => -(H s*A s+G s)
  let U' : ℝ → ℝ := fun s => -(H' s)*A s + (-G' s-H s*L' s)
  have hU (s : ℝ) (hs : s ∈ uIcc x p) : HasDerivAt U (U' s) s := by
    rw [uIcc_of_le hxp] at hs
    unfold U U'
    convert (((hH s hs).mul (hA s hs)).add (hG s hs)).neg using 1
    ring
  have hUi : IntervalIntegrable U' volume x p := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxp]
    exact (hH'.neg.mul hAc).add (hG'.neg.sub (hHc.mul hL'))
  constructor
  · change (∫ s in x..p, U' s) = G x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hU hUi]
    simp [U,hHp,hGp,hAx]
  let V : ℝ → ℝ := fun s => -(H s*A s^2+2*A s*G s)
  let V' : ℝ → ℝ := fun s =>
    -(H' s)*A s^2 + 2*A s*(-G' s-H s*L' s) - 2*(G s*L' s)
  have hV (s : ℝ) (hs : s ∈ uIcc x p) : HasDerivAt V (V' s) s := by
    rw [uIcc_of_le hxp] at hs
    unfold V V'
    convert (((hH s hs).mul ((hA s hs).pow 2)).add
      (((hA s hs).const_mul 2).mul (hG s hs))).neg using 1
    simp only [Pi.pow_apply]
    ring
  have hWi : IntervalIntegrable (fun s => -(H' s)*A s^2 + 2*A s*(-G' s-H s*L' s))
      volume x p := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxp]
    exact (hH'.neg.mul (hAc.pow 2)).add ((hAc.const_mul 2).mul (hG'.neg.sub (hHc.mul hL')))
  have hZi : IntervalIntegrable (fun s => 2*(G s*L' s)) volume x p := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxp]
    exact (hGc.mul hL').const_mul 2
  have hEndpoint := intervalIntegral.integral_eq_sub_of_hasDerivAt hV (hWi.sub hZi)
  simp only [V,hHp,hGp,hAx,zero_mul,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,
    neg_zero,sub_zero] at hEndpoint
  change (∫ s in x..p, -(H' s)*A s^2 + 2*A s*(-G' s-H s*L' s)) = _
  rw [show (∫ s in x..p, V' s) =
      (∫ s in x..p, -(H' s)*A s^2 + 2*A s*(-G' s-H s*L' s)) -
        2 * ∫ s in x..p, G s*L' s by
    change (∫ s in x..p, (-(H' s)*A s^2+2*A s*(-G' s-H s*L' s))-2*(G s*L' s)) = _
    rw [intervalIntegral.integral_sub hWi hZi,intervalIntegral.integral_const_mul]] at hEndpoint
  exact sub_eq_zero.mp hEndpoint

end WP.V5.Brownian.StationaryAnalytic
