import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelLocalContinuation

/-! Endpoint differentiation and integration by parts for actual complex line
integrals. All primitives are constructed using the proved Poincare lemma. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory Filter
open scoped Topology

lemma complexSegmentIntegral_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    {a : ℂ} (hstar : StarConvex ℝ a U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {p : ℂ} (hp : p ∈ U) : HasDerivAt (complexSegmentIntegral f a) (f p) p := by
  obtain ⟨V, hV, hcv, haV, hpV, hsub⟩ := exists_convex_path_patch hU (hstar.segment_subset hp)
  have hfV := hf.mono hsub
  obtain ⟨F, hF⟩ := hcv.exists_forall_hasDerivWithinAt hfV.differentiableOn
  have hd (z : ℂ) (hz : z ∈ V) : HasDerivAt F (f z) z := (hF z hz).hasDerivAt (hV.mem_nhds hz)
  have he : complexSegmentIntegral f a =ᶠ[𝓝 p] (fun z => F z - F a) := by
    filter_upwards [hV.mem_nhds hpV] with z hz
    exact complexSegmentIntegral_eq_sub_of_primitive hcv hfV.continuousOn hd haV hz
  exact ((hd p hpV).sub_const (F a)).congr_of_eventuallyEq he

lemma complexSegmentIntegral_product_rule {U : Set ℂ} (hcv : Convex ℝ U)
    {f f' g g' : ℂ → ℂ}
    (hf : ContinuousOn f U) (hf' : ContinuousOn f' U)
    (hg : ContinuousOn g U) (hg' : ContinuousOn g' U)
    (hfd : ∀ z ∈ U, HasDerivAt f (f' z) z)
    (hgd : ∀ z ∈ U, HasDerivAt g (g' z) z)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    complexSegmentIntegral (fun z => f' z * g z) a b +
      complexSegmentIntegral (fun z => f z * g' z) a b = f b * g b - f a * g a := by
  have h := complexSegmentIntegral_add hcv (hf'.mul hg) (hf.mul hg') ha hb
  simp only [Pi.mul_apply] at h
  change complexSegmentIntegral (f' * g) a b + complexSegmentIntegral (f * g') a b = _
  rw [← h]
  exact complexSegmentIntegral_eq_sub_of_primitive hcv ((hf'.mul hg).add (hf.mul hg'))
    (fun z hz => (hfd z hz).mul (hgd z hz)) ha hb

lemma complexSegmentIntegral_neg (f : ℂ → ℂ) (a b : ℂ) :
    complexSegmentIntegral (fun z => -f z) a b = -complexSegmentIntegral f a b := by
  unfold complexSegmentIntegral
  rw [intervalIntegral.integral_neg]
  ring

end WP.Analysis.PainleveBorel
