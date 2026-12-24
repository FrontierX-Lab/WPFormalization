import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspTrace
open Set MeasureTheory
open scoped _root_.Topology

def traceFlux (a:ℝ) (f:ℝ→ℝ) (u:ℝ):ℝ:=(u+a)*(f u)^2

def traceDerivative (a:ℝ) (f fp:ℝ→ℝ) (u:ℝ):ℝ:=(f u)^2+2*(u+a)*f u*fp u

lemma trace_flux_derivative (a:ℝ) (f fp:ℝ→ℝ) (u:ℝ) (hf:HasDerivAt f (fp u) u):
    HasDerivAt (traceFlux a f) (traceDerivative a f fp u) u := by
  convert ((hasDerivAt_id u).add_const a).mul (hf.pow 2) using 1
  · rfl
  · simp only [traceDerivative,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

lemma trace_derivative_upper (a:ℝ) (_ha:0 ≤ a) (f fp:ℝ→ℝ) (u:ℝ) (hu:u∈Icc (-a) 0):
    traceDerivative a f fp u ≤ 2*(f u)^2+a^2*(fp u)^2 := by
  have hs:(u+a)^2 ≤ a^2:=pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) 2
  have hm:=mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (fp u))
  dsimp only [traceDerivative]
  nlinarith [sq_nonneg (f u-(u+a)*fp u)]

/-- Genuine fixed-interval trace estimate, obtained by differentiating
(u+a)|f|² and integrating; no Sobolev/trace conclusion is an inputfield. -/
theorem real_annulus_trace (a:ℝ) (ha:0<a) (f fp:ℝ→ℝ)
    (hf:∀u∈Icc (-a) 0,HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Icc (-a) 0)) :
    (f 0)^2 ≤ (2/a)*(∫u in (-a)..0,(f u)^2)+a*(∫u in (-a)..0,(fp u)^2) := by
  have horder:-a ≤ (0:ℝ):=by linarith
  have hfc:ContinuousOn f (Icc (-a) 0):=fun u hu=>(hf u hu).continuousAt.continuousWithinAt
  have hdc:ContinuousOn (traceDerivative a f fp) (Icc (-a) 0):=by
    exact (hfc.pow 2).add (((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).mul hfc).mul hfp)
  have hid:IntervalIntegrable (traceDerivative a f fp) volume (-a) 0:=hdc.intervalIntegrable_of_Icc horder
  have hif:IntervalIntegrable (fun u=>(f u)^2) volume (-a) 0:=(hfc.pow 2).intervalIntegrable_of_Icc horder
  have hie:IntervalIntegrable (fun u=>(fp u)^2) volume (-a) 0:=(hfp.pow 2).intervalIntegrable_of_Icc horder
  have he:(∫u in (-a)..0,traceDerivative a f fp u)=a*(f 0)^2:=by
    have ht:(∫u in (-a)..0,traceDerivative a f fp u)=traceFlux a f 0-traceFlux a f (-a):=by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hid
      intro u hu
      have hu':u∈Icc (-a) 0:=by simpa only [uIcc_of_le horder] using hu
      exact trace_flux_derivative a f fp u (hf u hu')
    simpa only [traceFlux,neg_add_cancel,zero_add,zero_mul,sub_zero] using ht
  have hb:(∫u in (-a)..0,traceDerivative a f fp u) ≤
      ∫u in (-a)..0,(2*(f u)^2+a^2*(fp u)^2):=by
    exact intervalIntegral.integral_mono_on horder hid ((hif.const_mul 2).add (hie.const_mul (a^2)))
      (fun u hu=>trace_derivative_upper a ha.le f fp u hu)
  rw [he,intervalIntegral.integral_add (hif.const_mul 2) (hie.const_mul (a^2)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hb
  have hq:=div_le_div_of_nonneg_right hb ha.le
  convert hq using 1 <;> field_simp

end WP.V5.Spectral.CuspTrace
