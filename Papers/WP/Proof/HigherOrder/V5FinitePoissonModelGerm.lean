import Papers.WP.Proof.Analysis.V5SmallIndexGermAndWindow
import Papers.WP.Proof.HigherOrder.OriginPoissonNormalization
import Papers.WP.Proof.Analysis.CoefficientScaling

set_option maxHeartbeats 1200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

lemma actual_finite_poisson_model_germ (P : PsiTheory) (g p K : ℕ)
    (_hh : 0 < (complexity g p:ℝ)) (S Bc : ℂ → ℂ) (L : ℕ → ℂ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hS : AnalyticAt ℂ S 0)
    (hStr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S t = (extractionS t:ℂ))
    (hAa : ∀ j, AnalyticAt ℂ (originMarkedAmplitude P p j Bc L) 0)
    (hAr : ∀ j t, t ∈ Icc (0:ℝ) ρ → originMarkedAmplitude P p j Bc L t =
      (extractionB p t*markedCoefficient P p j (inverseY t):ℂ))
    (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0)
    (hFr : (fun t : ℝ => F t) =ᶠ[𝓝 0] (fun t => (finiteMarkedModelValue P g p K t:ℂ))) :
    F =ᶠ[𝓝 0] (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*
      normalizedFiniteMarkedModel P g p S Bc L K z) := by
  have hNa : AnalyticAt ℂ (normalizedFiniteMarkedModel P g p S Bc L K) 0 := by
    rw [normalizedFiniteMarkedModel_eq_phaseFamilyModel]
    unfold phaseFamilyModel
    exact (analyticAt_const.mul hS).cexp.mul
      (Finset.analyticAt_fun_sum _ (fun j hj => analyticAt_const.mul (hAa j)))
  apply WP.Analysis.V5.complex_germ_equal_of_right_trace F _ hF (analyticAt_const.mul hNa)
  filter_upwards [hFr,hStr,eventually_lt_nhds hρ,
    eventually_lt_nhds WP.Analysis.xCritical_pos_parameter] with t hFt hSt htρ htx ht0
  rw [hFt,normalizedFiniteMarkedModel_eq_phaseFamilyModel]
  have hxi : t ∈ Ico (0:ℝ) xCritical := ⟨ht0,htx⟩
  have hY := inverseY_branch t hxi
  have hmod := WP.Analysis.extraction_factorization_proof g p (inverseY t) hY.1
  rw [hY.2] at hmod
  have hsum : (∑ j ∈ Finset.range (K+1), (complexity g p:ℂ)⁻¹^j*
      originMarkedAmplitude P p j Bc L t) =
      (extractionB p t*realFiniteMarkedFactor P p (complexity g p) K (inverseY t):ℂ) := by
    simp only [realFiniteMarkedFactor,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hAr j t ⟨ht0,htρ.le⟩]
    simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,inv_pow]
    ring
  unfold phaseFamilyModel
  simp only [Pi.mul_apply,Complex.ofReal_natCast]
  rw [hsum,hSt ht0]
  unfold finiteMarkedModelValue
  rw [hmod]
  simp only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_exp,
    ←Complex.ofReal_div]
  congr 1
  ring

lemma actual_finite_poisson_real_ratio (P : PsiTheory) (g p K k : ℕ)
    (hh : 0 < (complexity g p:ℝ)) (S Bc : ℂ → ℂ) (L : ℕ → ℂ → ℂ)
    (F : ℂ → ℂ)
    (hEq : F =ᶠ[𝓝 0] (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*
      normalizedFiniteMarkedModel P g p S Bc L K z)) :
    (WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
      (Real.pi*extractionQ g p k/markedModel g p 0:ℂ)).re = realCoeff F k/extractionQ g p k := by
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by exact_mod_cast hh
    unfold Stable complexity at *
    omega
  have hm : markedModel g p 0 ≠ 0 := (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne'
  have hcoeff := WP.Analysis.coeff_congr_of_eventuallyEq _ _ hEq k
  rw [WP.Analysis.coeff_const_mul] at hcoeff
  have hre : realCoeff F k = (markedModel g p 0/Real.pi)*
      realCoeff (normalizedFiniteMarkedModel P g p S Bc L K) k := by
    unfold realCoeff
    rw [hcoeff,←Complex.ofReal_div,Complex.re_ofReal_mul]
  rw [←Complex.ofReal_mul,←Complex.ofReal_div,Complex.div_ofReal_re,hre]
  unfold realCoeff
  rw [div_div_eq_mul_div]
  field_simp [hm,Real.pi_ne_zero]

end WP.HigherOrder.V5
