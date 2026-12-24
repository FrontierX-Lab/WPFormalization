import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Papers.WP.Proof.Analysis.Painleve.Borel.RayVolterraScaling

/-! Actual straight-segment integrals of holomorphic functions on convex open
sets. The primitive is supplied by Mathlib's proved Poincare lemma. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

def complexSegmentIntegral (f : ℂ→ℂ) (a b : ℂ) : ℂ :=
  (b-a)*(∫ t : ℝ in 0..1, f (a+(t:ℂ)*(b-a)))

lemma complexSegmentIntegral_eq_sub_of_primitive {U : Set ℂ} (hU : Convex ℝ U)
    {f F : ℂ→ℂ} (hf : ContinuousOn f U) (hF : ∀ z∈U, HasDerivAt F (f z) z)
    {a b : ℂ} (ha : a∈U) (hb : b∈U) : complexSegmentIntegral f a b=F b-F a := by
  have hmem (t : ℝ) (ht : t∈Icc 0 1) : a+(t:ℂ)*(b-a)∈U := by
    simpa only [Complex.real_smul] using hU.add_smul_sub_mem ha hb ht
  have hline (t : ℝ) : HasDerivAt (fun r : ℝ => a+(r:ℂ)*(b-a)) (b-a) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt.mul_const (b-a)).const_add a
  have hd (t : ℝ) (ht : t∈Icc 0 1) :
      HasDerivAt (fun r : ℝ => F (a+(r:ℂ)*(b-a))) ((b-a)*f (a+(t:ℂ)*(b-a))) t := by
    simpa only [Function.comp_def, smul_eq_mul] using (hF _ (hmem t ht)).scomp t (hline t)
  have hc : ContinuousOn (fun t : ℝ => (b-a)*f (a+(t:ℂ)*(b-a))) (Icc 0 1) := by
    exact (hf.comp (by fun_prop) hmem).const_mul (b-a)
  have hcu : ContinuousOn (fun t : ℝ => (b-a)*f (a+(t:ℂ)*(b-a))) (uIcc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht)) hcu.intervalIntegrable
  simpa only [complexSegmentIntegral, intervalIntegral.integral_const_mul,
    Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
    add_sub_cancel] using he

lemma complexSegmentIntegral_triangle {U : Set ℂ} (hU : Convex ℝ U) (hopen : IsOpen U)
    {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f U) {a b c : ℂ}
    (ha : a∈U) (hb : b∈U) (hc : c∈U) :
    complexSegmentIntegral f a b+complexSegmentIntegral f b c=complexSegmentIntegral f a c := by
  obtain ⟨F,hF⟩ := hU.exists_forall_hasDerivWithinAt hf.differentiableOn
  have hp (z : ℂ) (hz : z∈U) : HasDerivAt F (f z) z := (hF z hz).hasDerivAt (hopen.mem_nhds hz)
  rw [complexSegmentIntegral_eq_sub_of_primitive hU hf.continuousOn hp ha hb,
    complexSegmentIntegral_eq_sub_of_primitive hU hf.continuousOn hp hb hc,
    complexSegmentIntegral_eq_sub_of_primitive hU hf.continuousOn hp ha hc]
  ring

lemma complexSegmentIntegral_zero_ray (f : ℂ→ℂ) (u : ℂ) (R : ℝ) :
    complexSegmentIntegral f 0 ((R:ℂ)*u)=∫ t : ℝ in 0..R, f ((t:ℂ)*u)*u := by
  rw [← complex_intervalIntegral_scale (fun t : ℝ => f ((t:ℂ)*u)*u) R]
  unfold complexSegmentIntegral
  simp only [sub_zero, zero_add]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  push_cast
  rw [show (t:ℂ)*((R:ℂ)*u)=((t:ℂ)*(R:ℂ))*u by ring]
  ring

end WP.Analysis.PainleveBorel
