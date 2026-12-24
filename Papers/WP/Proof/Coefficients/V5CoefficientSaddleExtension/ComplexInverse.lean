import Papers.WP.Proof.Coefficients.DegreeProfileRegularity
import Papers.WP.Proof.Coefficients.UniformSaddleMatching
import Math.Analysis.ComplexGermGluing

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Analysis
open scoped Topology

lemma actual_saddle_local_complex_extension (u : ℝ) (hu : u∈Icc (0:ℝ) (3/2)) :
    ∃ r : ℝ,0<r ∧ ∃ F : ℂ→ℂ,AnalyticOnNhd ℂ F (Metric.ball (u:ℂ) r) ∧
      ∀ t∈Icc (0:ℝ) (3/2),(t:ℂ)∈Metric.ball (u:ℂ) r → F (t:ℂ)=(saddleZeta t:ℂ) := by
  obtain ⟨R,hR,hzero⟩ := unscaled_kernel_zero_free_radius
  let z : ℝ := saddleZeta u
  have hz := (saddleZeta_spec u hu).1
  have hzn : ‖(z:ℂ)‖<R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];exact hz.2.trans_lt hR
  have hA := kernelComplexMean_analyticAt R (fun w hw => hzero w hw.le) (z:ℂ) hzn
  have he : kernelComplexMean (z:ℂ)=(u:ℂ) := by rw [kernelComplexMean_real,(saddleZeta_spec u hu).2]
  have hd : deriv kernelComplexMean (z:ℂ)≠0 := by
    intro hzero
    have hh := unscaledMean_deriv_lower z hz
    rw [(unscaledMean_hasDerivAt z hz).deriv,hzero,Complex.zero_re] at hh
    norm_num at hh
  let F := hA.hasStrictDerivAt.localInverse kernelComplexMean (deriv kernelComplexMean (z:ℂ)) (z:ℂ) hd
  have hF : AnalyticAt ℂ F (u:ℂ) := by simpa only [he] using hA.analyticAt_localInverse hd
  have hleft : ∀ᶠ w : ℂ in 𝓝 (z:ℂ),F (kernelComplexMean w)=w := hA.hasStrictDerivAt.eventually_left_inverse hd
  have hζ := saddleZeta_lipschitzOn.continuousOn u hu
  have ht : Tendsto (fun t : ℝ => (saddleZeta t:ℂ)) (𝓝[Icc (0:ℝ) (3/2)] u) (𝓝 (z:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hζ.tendsto
  have hmatch : ∀ᶠ t : ℝ in 𝓝[Icc (0:ℝ) (3/2)] u,F (t:ℂ)=(saddleZeta t:ℂ) := by
    filter_upwards [ht.eventually hleft,self_mem_nhdsWithin] with t ht htc
    rw [kernelComplexMean_real,(saddleZeta_spec t htc).2] at ht
    exact ht
  rw [eventually_nhdsWithin_iff] at hmatch
  obtain ⟨r,hr,ha,hm⟩ := complex_extension_ball_of_real_germ 0 (3/2) u
    (fun t => (saddleZeta t:ℂ)) F hF hmatch
  exact ⟨r,hr,F,ha,hm⟩

lemma actual_saddle_common_complex_extension :
    ∃ Ω : Set ℂ,IsOpen Ω ∧ (∀ u∈Icc (0:ℝ) (3/2),(u:ℂ)∈Ω) ∧
      ∃ F : ℂ→ℂ,AnalyticOnNhd ℂ F Ω ∧ ∀ u∈Icc (0:ℝ) (3/2),F (u:ℂ)=(saddleZeta u:ℂ) :=
  exists_common_complex_extension 0 (3/2) (fun u => (saddleZeta u:ℂ)) actual_saddle_local_complex_extension

end WP.V5.CoefficientsVolume.SaddleExtension
