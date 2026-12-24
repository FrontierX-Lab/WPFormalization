import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ComplexInverse

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Analysis
open scoped Topology

theorem regularized_saddle_analytic_extensions_proof :
    ∃ U : Set ℝ,IsOpen U ∧ Icc (0:ℝ) (3/2)⊆U ∧
      ∃ ζ χ : ℝ→ℝ,AnalyticOnNhd ℝ ζ U ∧ AnalyticOnNhd ℝ χ U ∧
        (∀ u∈U,0<χ u) ∧ ζ 0=0 ∧ χ 0=1/5 ∧
        (∀ u∈Icc (0:ℝ) (3/2),ζ u=saddleZeta u ∧ χ u=saddleChi u) ∧
        ∀ u∈Ioc (0:ℝ) (3/2),χ u=u/ζ u := by
  obtain ⟨Ω,hΩ,hcover,F,hF,hmatch⟩ := actual_saddle_common_complex_extension
  obtain ⟨R,hR,hzero⟩ := unscaled_kernel_zero_free_radius
  let ζ : ℝ→ℝ := fun u => (F (u:ℂ)).re
  let χ : ℝ→ℝ := fun u => (kernelLogSlope (F (u:ℂ))).re
  let U : Set ℝ := {u | (u:ℂ)∈Ω ∧ ‖F (u:ℂ)‖<R ∧ 0<χ u}
  have hζ (u : ℝ) (hu : (u:ℂ)∈Ω) : AnalyticAt ℝ ζ u := (hF _ hu).re_ofReal
  have hχ (u : ℝ) (hu : (u:ℂ)∈Ω) (hn : ‖F (u:ℂ)‖<R) : AnalyticAt ℝ χ u :=
    ((kernelLogSlope_analyticAt R (fun w hw => hzero w hw.le) _ hn).comp (hF _ hu)).re_ofReal
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hΩu := (hΩ.preimage Complex.continuous_ofReal).mem_nhds hu.1
    have hFu := ((hF _ hu.1).continuousAt.comp Complex.continuous_ofReal.continuousAt).norm
    have hχu := (hχ u hu.1 hu.2.1).continuousAt
    filter_upwards [hΩu,hFu.eventually (gt_mem_nhds hu.2.1),hχu.eventually (lt_mem_nhds hu.2.2)] with t htΩ htF htχ
    exact ⟨htΩ,htF,htχ⟩
  have hζmatch (u : ℝ) (hu : u∈Icc (0:ℝ) (3/2)) : ζ u=saddleZeta u := by
    dsimp only [ζ]
    rw [hmatch u hu,Complex.ofReal_re]
  have hχmatch (u : ℝ) (hu : u∈Icc (0:ℝ) (3/2)) : χ u=saddleChi u := by
    dsimp only [χ]
    rw [hmatch u hu]
    rfl
  have hcoverR : Icc (0:ℝ) (3/2)⊆U := by
    intro u hu
    have hz := (saddleZeta_spec u hu).1
    refine ⟨hcover u hu,?_,?_⟩
    · rw [hmatch u hu,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]
      exact hz.2.trans_lt hR
    · rw [hχmatch u hu]
      exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5) (saddleChi_lower u hu)
  have h0 : (0:ℝ)∈Icc (0:ℝ) (3/2) := by norm_num
  refine ⟨U,hU,hcoverR,ζ,χ,fun u hu => hζ u hu.1,fun u hu => hχ u hu.1 hu.2.1,
    fun _ hu => hu.2.2,?_,?_,fun u hu => ⟨hζmatch u hu,hχmatch u hu⟩,?_⟩
  · rw [hζmatch 0 h0,saddleZeta_zero]
  · rw [hχmatch 0 h0,saddleChi_zero]
  · intro u hu
    rw [hχmatch u ⟨hu.1.le,hu.2⟩,hζmatch u ⟨hu.1.le,hu.2⟩]
    have he := saddleChi_mul_saddleZeta u ⟨hu.1.le,hu.2⟩
    have hz := saddleZeta_pos u hu.1 hu.2
    apply (eq_div_iff hz.ne').mpr
    nlinarith only [he]

end WP.V5.CoefficientsVolume.SaddleExtension
