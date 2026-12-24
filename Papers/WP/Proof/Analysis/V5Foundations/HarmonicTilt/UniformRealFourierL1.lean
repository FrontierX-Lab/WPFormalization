import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.UniformRealFourierDefinitions
/-! A complete proved first inverse-h real Fourier integral budget, uniform
in functions sharing the stated central and outer primitive bounds. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP.Analysis WP.V5.FoundationsHarmonicGaussianProof MeasureTheory Set
open scoped Topology

lemma uniform_real_fourier_l1 (δ C β c q:ℝ) (hδ:0 < δ) (hδπ:δ ≤ Real.pi)
    (hC:0 < C) (hβ:0 < β) (hc:0 < c) (hq:0 ≤ q) (hq1:q < 1) :
    ∃ D:ℝ,0 < D ∧ ∀v:ℝ,∀f:ℝ→ℂ,c ≤ v → Continuous f →
      (∀h:ℕ,4 ≤ h → ∀t:ℝ,|t/Real.sqrt (h:ℝ)| ≤ δ →
        |(f (t/Real.sqrt (h:ℝ))^h).re-Real.exp (-v/2*t^2)| ≤
          C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2)) →
      (∀u∈Icc (-Real.pi) Real.pi,δ ≤ |u| → ‖f u‖ ≤ q) →
      ∀h:ℕ,4 ≤ h →
        Integrable (fun t:ℝ => |scaledRealFourier f h t-varianceGaussian v t|) volume ∧
        (∫t:ℝ,|scaledRealFourier f h t-varianceGaussian v t|) ≤ D/(h:ℝ) := by
  obtain ⟨G,hG,hGeo⟩ := geometric_outer_first_rate q hq hq1
  let I4 := ∫t:ℝ,|t|^4*Real.exp (-β*t^2)
  let I6 := ∫t:ℝ,|t|^6*Real.exp (-β*t^2)
  let I2 := ∫t:ℝ,|t|^2*Real.exp (-(c/2)*t^2)
  have hI4 : 0 ≤ I4 := integral_nonneg (fun t => by positivity)
  have hI6 : 0 ≤ I6 := integral_nonneg (fun t => by positivity)
  have hI2 : 0 ≤ I2 := integral_nonneg (fun t => by positivity)
  let D := C*(I4+I6)+G+I2/δ^2+1
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro v f hcv hf hcentral hgap h hh
  have hv : 0 < v := hc.trans_le hcv
  have hhp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  let r := Real.sqrt (h:ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hhp
  have hpoint (t:ℝ) : |scaledRealFourier f h t-varianceGaussian v t| ≤
      C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2)+
        geometricOuterEnvelope q h t+gaussianOuterTail δ (c/2) h t := by
    let u := t/r
    have huAbs : |u|=|t|/r := by dsimp [u];rw [abs_div,abs_of_pos hr]
    have hGaussian : varianceGaussian v t ≤ Real.exp (-(c/2)*t^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hcv (sq_nonneg t)]
    have hEnv : 0 ≤ C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2) := by positivity
    have hGeo0 : 0 ≤ geometricOuterEnvelope q h t := by unfold geometricOuterEnvelope;split_ifs <;> positivity
    have hTail0 : 0 ≤ gaussianOuterTail δ (c/2) h t := by unfold gaussianOuterTail;split_ifs <;> positivity
    by_cases hInner:|t| ≤ δ*r
    · have huδ : |u| ≤ δ := by rw [huAbs];exact (div_le_iff₀ hr).mpr hInner
      have hCut : |t| ≤ Real.pi*r := hInner.trans (mul_le_mul_of_nonneg_right hδπ hr.le)
      have he := hcentral h hh t huδ
      rw [scaledRealFourier,ite_eq_left hCut]
      change |(f u^h).re-Real.exp (-v/2*t^2)| ≤ _
      nlinarith
    · have hOut : δ*r < |t| := lt_of_not_ge hInner
      have hTailEq : gaussianOuterTail δ (c/2) h t=Real.exp (-(c/2)*t^2) := by
        unfold gaussianOuterTail
        rw [ite_eq_left hOut]
      by_cases hCut:|t| ≤ Real.pi*r
      · have huPi : u∈Icc (-Real.pi) Real.pi := by
          apply abs_le.mp
          rw [huAbs]
          exact (div_le_iff₀ hr).mpr hCut
        have huδ : δ ≤ |u| := by rw [huAbs];exact (le_div_iff₀ hr).mpr hOut.le
        have hPower : ‖f u^h‖ ≤ q^h := by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hgap u huPi huδ) h
        have habs : |(f u^h).re-varianceGaussian v t| ≤ ‖f u^h‖+varianceGaussian v t := by
          have he := abs_sub (f u^h).re (varianceGaussian v t)
          rw [abs_of_pos (show 0 < varianceGaussian v t from Real.exp_pos _)] at he
          exact he.trans (add_le_add (Complex.abs_re_le_norm _) le_rfl)
        rw [scaledRealFourier,ite_eq_left hCut,geometricOuterEnvelope,ite_eq_left hCut,hTailEq]
        exact (habs.trans (add_le_add hPower hGaussian)).trans (by linarith)
      · rw [scaledRealFourier,ite_eq_right hCut,zero_sub,abs_neg,hTailEq,abs_of_pos (show 0 < varianceGaussian v t from Real.exp_pos _)]
        exact hGaussian.trans (by linarith)
  have hA4 := abs_pow_gaussian_integrable β hβ 4
  have hA6 := abs_pow_gaussian_integrable β hβ 6
  have hA : Integrable (fun t:ℝ => C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2)) volume := by
    convert (hA4.add hA6).const_mul (C/(h:ℝ)) using 1
    ext t
    simp only [Pi.add_apply]
    ring
  have hO := geometricOuterEnvelope_integrable q h
  have hT := gaussianOuterTail_integrable δ (c/2) (by positivity) h
  have hSmall : Integrable (fun t:ℝ => |scaledRealFourier f h t-varianceGaussian v t|) volume := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using
      ((scaledRealFourier_integrable f hf h).sub (varianceGaussian_integrable v hv)).norm
  refine ⟨hSmall,?_⟩
  have hIA : (∫t:ℝ,C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2))=(C/(h:ℝ))*(I4+I6) := by
    calc
      _ = ∫t:ℝ,(C/(h:ℝ))*(|t|^4*Real.exp (-β*t^2)+|t|^6*Real.exp (-β*t^2)) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun t => by ring)
      _ = (C/(h:ℝ))*(∫t:ℝ,|t|^4*Real.exp (-β*t^2)+|t|^6*Real.exp (-β*t^2)) := integral_const_mul _ _
      _ = _ := by congr 1;exact integral_add hA4 hA6
  calc
    _ ≤ ∫t:ℝ,C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2)+
        geometricOuterEnvelope q h t+gaussianOuterTail δ (c/2) h t :=
      integral_mono hSmall ((hA.add hO).add hT) hpoint
    _ = (C/(h:ℝ))*(I4+I6)+(∫t:ℝ,geometricOuterEnvelope q h t)+(∫t:ℝ,gaussianOuterTail δ (c/2) h t) := by
      have he1 := integral_add hA hO
      have he2 := integral_add (hA.add hO) hT
      simp only [Pi.add_apply] at he1 he2
      rw [he2,he1,hIA]
    _ ≤ (C/(h:ℝ))*(I4+I6)+G/(h:ℝ)+I2/(δ^2*(h:ℝ)) :=
      add_le_add (add_le_add le_rfl (hGeo h (by omega))) (gaussian_outer_first_rate δ (c/2) hδ (by positivity) h (by omega))
    _ = (C*(I4+I6)+G+I2/δ^2)/(h:ℝ) := by ring
    _ ≤ D/(h:ℝ) := div_le_div_of_nonneg_right (by dsimp [D];linarith) hhp.le

end WP.V5.FoundationsTiltedSaddleProof
