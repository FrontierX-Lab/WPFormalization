import Papers.WP.Proof.Analysis.Painleve.Borel.ComplexSegmentPrimitive
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionDerivative

/-! Literal contour localization of a quadratic convolution into a linear
endpoint term and a central integral. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma complexSegmentIntegral_reflection (f : ℂ → ℂ) (p a b : ℂ) :
    complexSegmentIntegral (fun s => f (p - s)) a b =
      complexSegmentIntegral f (p - b) (p - a) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => f (p - b + (t : ℂ) * (b - a))) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at h
  unfold complexSegmentIntegral
  rw [show p - a - (p - b) = b - a by ring]
  congr 1
  convert h using 1
  congr 1
  funext t
  push_cast
  congr 1
  ring

lemma segmentConvolution_eq_segmentIntegral (f g : ℂ → ℂ) (p : ℂ) :
    segmentConvolution f g p =
      complexSegmentIntegral (fun s => f (p - s) * g s) 0 p := by
  unfold segmentConvolution complexSegmentIntegral
  simp only [sub_zero, zero_add]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => f ((1 - (t : ℂ)) * p) * g ((t : ℂ) * p))
    (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at h
  congr 1
  calc
    _ = ∫ t : ℝ in 0..1, f ((1 - ((1 - t : ℝ) : ℂ)) * p) *
          g (((1 - t : ℝ) : ℂ) * p) := by
      apply intervalIntegral.integral_congr
      intro t _
      push_cast
      ring_nf
    _ = ∫ t : ℝ in 0..1, f ((1 - (t : ℂ)) * p) * g ((t : ℂ) * p) := h
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show (1 - (t : ℂ)) * p = p - (t : ℂ) * p by ring]

/-- A genuine contour identity. The near-endpoint term is linear in the
unknown values `f s`; its kernel only samples `f (p-s)`. -/
lemma segmentConvolution_localize {U : Set ℂ} (hcv : Convex ℝ U) (hU : IsOpen U)
    {f : ℂ → ℂ} {p a : ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfr : AnalyticOnNhd ℂ (fun s => f (p - s)) U)
    (h0 : 0 ∈ U) (ha : a ∈ U) (hpa : p - a ∈ U) (hp : p ∈ U) :
    segmentConvolution f f p =
      2 * complexSegmentIntegral (fun s => f (p - s) * f s) a p +
        complexSegmentIntegral (fun s => f (p - s) * f s) (p - a) a := by
  let F : ℂ → ℂ := fun s => f (p - s) * f s
  have hF : AnalyticOnNhd ℂ F U := hfr.mul hf
  have hsymm : (fun s => F (p - s)) = F := by
    funext s
    dsimp only [F]
    rw [sub_sub_cancel]
    exact mul_comm _ _
  have hreflect := complexSegmentIntegral_reflection F p 0 a
  rw [hsymm, sub_zero] at hreflect
  have h1 := complexSegmentIntegral_triangle hcv hU hF h0 ha hp
  have h2 := complexSegmentIntegral_triangle hcv hU hF hpa ha hp
  rw [segmentConvolution_eq_segmentIntegral]
  change complexSegmentIntegral F 0 p =
    2 * complexSegmentIntegral F a p + complexSegmentIntegral F (p - a) a
  linear_combination -h1 - h2 + hreflect

lemma complexSegmentIntegral_intervalIntegrable {U : Set ℂ} (hcv : Convex ℝ U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    IntervalIntegrable (fun t : ℝ => f (a + (t : ℂ) * (b - a))) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  apply hf.comp (by fun_prop)
  intro t ht
  simpa only [Complex.real_smul] using hcv.add_smul_sub_mem ha hb ht

lemma complexSegmentIntegral_add {U : Set ℂ} (hcv : Convex ℝ U)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    complexSegmentIntegral (fun s => f s + g s) a b =
      complexSegmentIntegral f a b + complexSegmentIntegral g a b := by
  unfold complexSegmentIntegral
  rw [intervalIntegral.integral_add
    (complexSegmentIntegral_intervalIntegrable hcv hf ha hb)
    (complexSegmentIntegral_intervalIntegrable hcv hg ha hb), mul_add]

end WP.Analysis.PainleveBorel
