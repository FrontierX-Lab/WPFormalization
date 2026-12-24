import Papers.WP.Proof.Analysis.Painleve.GIKM.BorelRealSign
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHLocalData

/-! The normalized singular coefficient is a genuine Abelian limit of the
same actual Borel function. This does not evaluate its numerical magnitude or
identify any ordered lateral Laplace jump. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric WP.External.PainleveAnalytic
open scoped Topology

/-- Every normalized continuous local decomposition of the actual Borel
function has this same left real limit. Analytic local data supply these
hypotheses; no jump estimate is assumed. -/
theorem borel_normalized_connection_limit {S : ℂ} {α β : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hα : ContinuousAt α 1) (hβ : ContinuousAt β 1) (hα1 : α 1 = 1)
    (he : ∀ z ∈ ball (1 : ℂ) r, z ∈ borelSlit →
      slitBorelH z = S * (Complex.sqrt (1 - z))⁻¹ * α z + β z) :
    Tendsto (fun x : ℝ => (Real.sqrt (1 - x) : ℂ) * slitBorelH (x : ℂ))
      (𝓝[<] 1) (𝓝 S) := by
  have hxlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hαlim : Tendsto (fun x : ℝ => α (x : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, hα1] using hα.tendsto.comp hxlim
  have hβlim : Tendsto (fun x : ℝ => β (x : ℂ)) (𝓝[<] 1) (𝓝 (β 1)) := by
    simpa only [Function.comp_def] using hβ.tendsto.comp hxlim
  have hroot : Tendsto (fun x : ℝ => (Real.sqrt (1 - x) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (Real.sqrt (1 - x) : ℂ)) := by fun_prop
    simpa only [sub_self, Real.sqrt_zero, Complex.ofReal_zero] using
      (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => S * α (x : ℂ) +
      (Real.sqrt (1 - x) : ℂ) * β (x : ℂ)) (𝓝[<] 1) (𝓝 (S * 1 + 0 * β 1)) :=
    ((tendsto_const_nhds (x := S)).mul hαlim).add (hroot.mul hβlim)
  have hform : (fun x : ℝ => (Real.sqrt (1 - x) : ℂ) * slitBorelH (x : ℂ)) =ᶠ[𝓝[<] 1]
      (fun x : ℝ => S * α (x : ℂ) + (Real.sqrt (1 - x) : ℂ) * β (x : ℂ)) := by
    have hmin : 0 < min r 1 := lt_min hr (by norm_num)
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) - min r 1 < 1 by linarith)] with x hx
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    have hxr : 1 - x < r := by have := min_le_left r 1; linarith [hx.1]
    have hx0 : 0 < x := by have := min_le_right r 1; linarith [hx.1]
    have hm : (x : ℂ) ∈ ball (1 : ℂ) r := by
      simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx.2), neg_sub] using hxr
    have hs : (x : ℂ) ∈ borelSlit := unit_ball_subset_borelSlit (by
      simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0] using hx.2)
    have hsq : Complex.sqrt (1 - (x : ℂ)) = (Real.sqrt (1 - x) : ℂ) := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
      simpa only [Complex.ofReal_re] using
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hpos.le)
    have hn : (Real.sqrt (1 - x) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [he _ hm hs, hsq]
    field_simp [hn]
  have hlim' : Tendsto (fun x : ℝ => S * α (x : ℂ) +
      (Real.sqrt (1 - x) : ℂ) * β (x : ℂ)) (𝓝[<] 1) (𝓝 S) := by
    simpa only [mul_one, zero_mul, add_zero] using hlim
  exact hlim'.congr' hform.symm

/-- The normalized coefficient cannot depend on a choice of analytic local
factors of the same actual Borel function. -/
theorem borel_normalized_connection_unique {S T : ℂ} {α β γ δ : ℂ → ℂ} {r u : ℝ}
    (hr : 0 < r) (hu : 0 < u)
    (hα : ContinuousAt α 1) (hβ : ContinuousAt β 1) (hα1 : α 1 = 1)
    (hγ : ContinuousAt γ 1) (hδ : ContinuousAt δ 1) (hγ1 : γ 1 = 1)
    (he : ∀ z ∈ ball (1 : ℂ) r, z ∈ borelSlit →
      slitBorelH z = S * (Complex.sqrt (1 - z))⁻¹ * α z + β z)
    (hf : ∀ z ∈ ball (1 : ℂ) u, z ∈ borelSlit →
      slitBorelH z = T * (Complex.sqrt (1 - z))⁻¹ * γ z + δ z) : S = T :=
  tendsto_nhds_unique (borel_normalized_connection_limit hr hα hβ hα1 he)
    (borel_normalized_connection_limit hu hγ hδ hγ1 hf)

/-- The original normalized coefficient is real and strictly negative. Its
magnitude and any lateral-jump ordering remain separate mathematical tasks. -/
theorem borel_normalized_connection_sign {S : ℂ}
    (hlim : Tendsto (fun x : ℝ => (Real.sqrt (1 - x) : ℂ) * slitBorelH (x : ℂ))
      (𝓝[<] 1) (𝓝 S)) (hS : S ≠ 0) : S.im = 0 ∧ S.re < 0 := by
  have him : S.im = 0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [Function.comp_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      slitBorelH_im_eq_zero_real hx, mul_zero, zero_mul, add_zero]
  have hre : S.re ≤ 0 := by
    apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa only [Function.comp_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (1 - x))
        (slitBorelH_re_neg_real hx).le
  refine ⟨him, lt_of_le_of_ne hre ?_⟩
  intro hz
  apply hS
  apply Complex.ext
  · exact hz
  · exact him

end WP.Analysis.PainleveBorel

namespace WP.Analysis.PainleveCCHActual
open PainleveBorel Set Filter Metric
open scoped Topology

/-- The frozen joint actual local witness has the actual normalized Abelian limit. -/
theorem actualCCHLocalS_limit :
    Tendsto (fun x : ℝ => (Real.sqrt (1 - x) : ℂ) * slitBorelH (x : ℂ))
      (𝓝[<] 1) (𝓝 actualCCHLocalS) := by
  rcases actualCCHLocal_spec with ⟨hr, _, hα, hβ, hα1, _, he⟩
  have hm : (1 : ℂ) ∈ closedBall (1 : ℂ) (2 * actualCCHLocalRadius) := by
    simp only [mem_closedBall, dist_self]
    positivity
  exact borel_normalized_connection_limit (by positivity) (hα _ hm).continuousAt
    (hβ _ hm).continuousAt hα1 he

/-- Sign and reality follow from the actual rational Borel series and normalized
local decomposition, without a numerical Stokes evaluation. -/
theorem actualCCHLocalS_sign : actualCCHLocalS.im = 0 ∧ actualCCHLocalS.re < 0 :=
  borel_normalized_connection_sign actualCCHLocalS_limit
    actualCCHLocal_spec.2.2.2.2.2.1

end WP.Analysis.PainleveCCHActual
