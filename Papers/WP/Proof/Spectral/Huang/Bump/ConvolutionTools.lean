import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalCountProof
open MeasureTheory Set Function
open scoped Convolution

def realConvolution (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, f t * g (x-t)

lemma realConvolution_eq (f g : ℝ → ℝ) : realConvolution f g = f ⋆ g := rfl

lemma realConvolution_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hcg : HasCompactSupport g) :
    Continuous (realConvolution f g) := by
  rw [realConvolution_eq]
  exact hcg.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hf.locallyIntegrable hg

lemma realConvolution_compact {f g : ℝ → ℝ}
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    HasCompactSupport (realConvolution f g) := by
  rw [realConvolution_eq]
  exact hcf.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcg

lemma realConvolution_integral {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, realConvolution f g x) = (∫ x, f x) * (∫ x, g x) := by
  rw [realConvolution_eq]
  exact integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

lemma realConvolution_nonneg {f g : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ realConvolution f g x := by
  intro x
  exact integral_nonneg (fun t => mul_nonneg (hf t) (hg (x-t)))

lemma realConvolution_even {f g : ℝ → ℝ} (hf : Function.Even f) (hg : Function.Even g) :
    Function.Even (realConvolution f g) := by
  intro x
  change (∫ t, f t * g (-x-t)) = ∫ t, f t * g (x-t)
  rw [← integral_neg_eq_self (fun t => f t * g (-x-t))]
  apply integral_congr_ae
  filter_upwards with t
  rw [hf]
  have he : -x- -t = -(x-t) := by ring
  rw [he,hg]

lemma realConvolution_radius {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ∀ x, R < |x| → f x = 0) (hg : ∀ x, S < |x| → g x = 0) :
    ∀ x, R+S < |x| → realConvolution f g x = 0 := by
  intro x hx
  change (∫ t, f t * g (x-t)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with t
  change f t * g (x-t) = 0
  by_cases ht : R < |t|
  · rw [hf t ht,zero_mul]
  · have htx : S < |x-t| := by
      have habs : |x| ≤ |t|+|x-t| := by
        have he : t+(x-t) = x := by ring
        simpa only [he] using abs_add_le t (x-t)
      linarith [le_of_not_gt ht]
    rw [hg (x-t) htx,mul_zero]

lemma realConvolution_bound {f g : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g)
    (hfpos : ∀ x, 0 ≤ f x) (hfint : (∫ x, f x) = 1)
    (_hB : 0 ≤ B) (hgB : ∀ x, |g x| ≤ B) :
    ∀ x, |realConvolution f g x| ≤ B := by
  intro x
  have hi : Integrable (fun t => f t*g (x-t)) :=
    hcg.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf.locallyIntegrable hg x
  have hif : Integrable f := hf.integrable_of_hasCompactSupport hcf
  calc
    _ ≤ ∫ t, |f t * g (x-t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, f t*B := by
      apply integral_mono hi.abs (hif.mul_const B)
      intro t
      change |f t * g (x-t)| ≤ f t * B
      rw [abs_mul,abs_of_nonneg (hfpos t)]
      exact mul_le_mul_of_nonneg_left (hgB (x-t)) (hfpos t)
    _ = B := by rw [integral_mul_const,hfint,one_mul]

end WP.V5.Spectral.CriticalCountProof
