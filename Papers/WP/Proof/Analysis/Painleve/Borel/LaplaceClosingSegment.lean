import Papers.WP.Proof.Analysis.Painleve.Borel.ComplexSegmentPrimitive
import Papers.WP.Proof.Analysis.Painleve.Borel.ClosingSegmentGeometry
import Papers.WP.Proof.Analysis.Painleve.Borel.UniformConeBorelGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open scoped Topology

def nativeBorelLaplaceKernel (x p : ℂ) : ℂ := Complex.exp (-x*p)*slitBorelH p

lemma nativeBorelLaplaceKernel_cone_analytic (x : ℂ) (σ : ℝ) {η : ℝ} (hη : 0<η) :
    AnalyticOnNhd ℂ (nativeBorelLaplaceKernel x) (signedSlitCone σ η) := by
  intro p hp
  exact (by fun_prop : AnalyticAt ℂ (fun z => Complex.exp (-x*z)) p).mul
    (slitBorelH_analytic p (signedSlitCone_subset_borelSlit σ hη hp))

lemma nativeBorelLaplaceKernel_mix_bound {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im)
    (x : ℂ) (R : ℝ) (hR : 0≤R) {t : ℝ} (ht : t∈Icc 0 1) :
    ‖nativeBorelLaplaceKernel x ((R:ℂ)*rayDirectionMix u v t)‖≤
      (1/8:ℝ)*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R) := by
  have hb := slitBorelH_scaled_direction_bound hm (rayDirectionMix_norm_le hu hv ht)
    (rayDirectionMix_abs_im_lower hσ hdu hdv ht) R hR
  have hRe := rayDirectionMix_product_re_lower x u v ht
  have he : (-x*((R:ℂ)*rayDirectionMix u v t)).re= -R*(x*rayDirectionMix u v t).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im]
    ring
  unfold nativeBorelLaplaceKernel
  rw [norm_mul, Complex.norm_exp, he]
  calc
    _ ≤ Real.exp (-R*(x*rayDirectionMix u v t).re)*
        ((1/8:ℝ)*Real.exp ((8/m+1)*R)) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = (1/8:ℝ)*Real.exp (-R*(x*rayDirectionMix u v t).re+(8/m+1)*R) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith

lemma nativeLaplace_closing_bound {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im)
    (x : ℂ) (R : ℝ) (hR : 0≤R) :
    ‖complexSegmentIntegral (nativeBorelLaplaceKernel x) ((R:ℂ)*u) ((R:ℂ)*v)‖≤
      (‖v-u‖/8)*(R*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R)) := by
  have hi : ‖∫ t : ℝ in 0..1, nativeBorelLaplaceKernel x
      ((R:ℂ)*u+(t:ℂ)*((R:ℂ)*v-(R:ℂ)*u))‖≤
      (1/8:ℝ)*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => nativeBorelLaplaceKernel x
        ((R:ℂ)*u+(t:ℂ)*((R:ℂ)*v-(R:ℂ)*u)))
      (C := (1/8:ℝ)*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R))
      (fun t ht => by
        rw [closingSegment_eq_scaled_mix]
        exact nativeBorelLaplaceKernel_mix_bound hu hv hσ hm hdu hdv x R hR
          (Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)))
    simpa only [sub_zero, abs_one, mul_one] using h
  have hn : ‖(R:ℂ)*v-(R:ℂ)*u‖=R*‖v-u‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hR]
  unfold complexSegmentIntegral
  rw [norm_mul, hn]
  calc
    _ ≤ (R*‖v-u‖)*((1/8:ℝ)*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

lemma nativeLaplace_closing_tendsto_zero {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {σ m : ℝ} (hσ : |σ|=1) (hm : 0 < m) (hdu : m≤σ*u.im) (hdv : m≤σ*v.im)
    {x : ℂ} (hxu : 8/m+1<(x*u).re) (hxv : 8/m+1<(x*v).re) :
    Tendsto (fun R : ℝ => complexSegmentIntegral (nativeBorelLaplaceKernel x)
      ((R:ℂ)*u) ((R:ℂ)*v)) atTop (𝓝 0) := by
  have hδ : 0 < min (x*u).re (x*v).re-(8/m+1) := sub_pos.mpr (lt_min hxu hxv)
  apply squeeze_zero_norm' (a := fun R : ℝ => (‖v-u‖/8)*
    (R*Real.exp (-(min (x*u).re (x*v).re-(8/m+1))*R)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact nativeLaplace_closing_bound hu hv hσ hm hdu hdv x R hR
  · simpa only [Real.rpow_one, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hδ).const_mul (‖v-u‖/8)

end WP.Analysis.PainleveBorel
