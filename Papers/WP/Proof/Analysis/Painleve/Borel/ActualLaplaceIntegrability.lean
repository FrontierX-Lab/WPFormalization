import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayL1
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Actual off-ray Laplace integrals and all polynomial moments on their
proved convergence half-plane. No classification of native solutions is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open WP.External.PainleveAnalytic

def nativeLaplaceIntegrand (n : ℕ) (u x : ℂ) (t : ℝ) : ℂ :=
  (-((t:ℂ)*u))^n*Complex.exp (-x*((t:ℂ)*u))*slitBorelH ((t:ℂ)*u)*u

def nativeLaplaceMoment (n : ℕ) (u x : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, nativeLaplaceIntegrand n u x t

def nativeLaplace (u x : ℂ) : ℂ := nativeLaplaceMoment 0 u x

def nativeLaplaceDomain (u : ℂ) : Set ℂ :=
  {x | rayVolterraWeight (2/|u.im|)<(x*u).re}

lemma nativeLaplaceDomain_open (u : ℂ) : IsOpen (nativeLaplaceDomain u) := by
  apply isOpen_lt continuous_const
  fun_prop

lemma nativeLaplaceIntegrand_continuous (n : ℕ) {u : ℂ} (him : u.im≠0) (x : ℂ) :
    Continuous (nativeLaplaceIntegrand n u x) := by
  have hh := slitBorelH_unitRay_continuous him
  unfold nativeLaplaceIntegrand
  fun_prop

lemma nativeLaplaceIntegrand_norm_bound (n : ℕ) {u : ℂ} (hunit : ‖u‖=1)
    (him : u.im≠0) (x : ℂ) (t : ℝ) (ht : 0≤t) :
    ‖nativeLaplaceIntegrand n u x t‖ ≤
      rayVolterraRadius (2/|u.im|)*t^n*
        Real.exp (-((x*u).re-rayVolterraWeight (2/|u.im|))*t) := by
  have hexp : (-x*((t:ℂ)*u)).re = -t*(x*u).re := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im]
    ring
  have hp : ‖(t:ℂ)*u‖=t := by rw [norm_mul, Complex.norm_of_nonneg ht, hunit, mul_one]
  have hH := slitBorelH_unitRay_exp_bound hunit him t ht
  unfold nativeLaplaceIntegrand
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, hp, hunit, mul_one, Complex.norm_exp, hexp]
  calc
    _ ≤ (t^n*Real.exp (-t*(x*u).re))*(rayVolterraRadius (2/|u.im|)*
        Real.exp (rayVolterraWeight (2/|u.im|)*t)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = (rayVolterraRadius (2/|u.im|)*t^n)*
      (Real.exp (-t*(x*u).re)*Real.exp (rayVolterraWeight (2/|u.im|)*t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

lemma integrableOn_natPow_exp_neg_mul (n : ℕ) {δ : ℝ} (hδ : 0<δ) :
    IntegrableOn (fun t : ℝ => t^n*Real.exp (-δ*t)) (Ioi 0) := by
  have he := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n:ℝ)) (p := 1) (b := δ) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num) hδ
  simpa only [Real.rpow_natCast, Real.rpow_one] using he

lemma nativeLaplaceMoment_integrable (n : ℕ) {u : ℂ} (hunit : ‖u‖=1)
    (him : u.im≠0) {x : ℂ} (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (nativeLaplaceIntegrand n u x) (Ioi 0) := by
  have hδ : 0<(x*u).re-rayVolterraWeight (2/|u.im|) := sub_pos.mpr hx
  have hm := (integrableOn_natPow_exp_neg_mul n hδ).const_mul (rayVolterraRadius (2/|u.im|))
  apply hm.mono' (nativeLaplaceIntegrand_continuous n him x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [mul_assoc] using nativeLaplaceIntegrand_norm_bound n hunit him x t ht.le

lemma nativeLaplace_eq_original (φ ξ : ℝ) :
    nativeLaplace (Complex.exp (Complex.I*(φ:ℂ))) (ξ:ℂ)=laplaceAlong slitBorelH φ ξ := by
  simp only [nativeLaplace, nativeLaplaceMoment, nativeLaplaceIntegrand, pow_zero, one_mul,
    laplaceAlong, ray]

end WP.Analysis.PainleveBorel
