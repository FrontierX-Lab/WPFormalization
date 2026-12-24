import Papers.WP.Proof.HigherOrder.V5ActualSmallMomentDifference
import Papers.WP.Proof.Volumes.UniformLeadingGaussianCharts

/-! Full QL2 from actual Gaussian charts, actual leading errors and a fixed
Cauchy circle retaining the zero factor. No normalized-radius theorem or
unproved MGF comparison is imported. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP Set Filter
open scoped Topology

theorem real_mgf_error_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ u : ℝ, |u| ≤ c*Real.sqrt M →
        Summable (fun k : ℕ => cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) ∧
        |Real.log (momentSeries P g p x μ σ u)-u^2/2| ≤
          C/Real.sqrt M*(|u|+|u|^3) := by
  obtain ⟨ρ,C,D,hρ,hC,hD,hcharts⟩ := uniform_actual_leading_gaussian_charts P p hp
  obtain ⟨E,H,hE,hH,_,hrel⟩ := marked_leading_relative_error P p hp
  let G : ℝ := D*Real.exp (256*C)
  let d : ℝ := Real.exp (-(C+D))
  let K : ℝ := 16*G*Real.sqrt E/d+8*E
  let F : ℝ := K+(4*C+8*D)/ρ
  let c : ℝ := min (ρ/4) (ρ/(8*D))
  let M₀ : ℝ := max H (max (8*E) (max 1 ((32/ρ)^2)))
  have hG : 0 < G := by dsimp [G]; positivity
  have hd : 0 < d := Real.exp_pos _
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hM₀1 : 1 ≤ M₀ := (le_max_left 1 _).trans ((le_max_right (8*E) _).trans (le_max_right H _))
  refine ⟨c,F,M₀,hc,hF,zero_lt_one.trans_le hM₀1,?_⟩
  intro g hs x hx h μ σ M hM u hu
  have hM1 : 1 ≤ M := hM₀1.trans hM
  have hMp : 0 < M := zero_lt_one.trans_le hM1
  have hroot : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMp
  have hMh : M ≤ h := min_le_left _ _
  have hh : 0 < h := hMp.trans_le hMh
  have hhH : H ≤ h := (le_max_left H _).trans (hM.trans hMh)
  have hh8E : 8*E ≤ h := ((le_max_left (8*E) _).trans (le_max_right H _)).trans (hM.trans hMh)
  have hh2E : 2*E ≤ h := by linarith
  have hRbound : (32/ρ)^2 ≤ M :=
    ((le_max_right 1 _).trans ((le_max_right (8*E) _).trans (le_max_right H _))).trans hM
  have hroot32 : 32/ρ ≤ Real.sqrt M := by
    have he := Real.sqrt_le_sqrt hRbound
    rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 32/ρ)] at he
  let R : ℝ := ρ*Real.sqrt M
  have hR32 : 32 ≤ R := by
    have he := (div_le_iff₀ hρ).mp hroot32
    simpa only [mul_comm,R] using he
  have hR : 0 < R := by linarith
  obtain ⟨⟨L,A,hLa,hL0,hL1,hL2,hbL,hAa,hA0,hbA,htrace⟩,_⟩ := hcharts g hs hh x hx hMp
  have huquarter : |u| ≤ R/4 := by
    have he := mul_le_mul_of_nonneg_right (min_le_left (ρ/4) (ρ/(8*D))) hroot.le
    dsimp only [c] at hu
    dsimp only [R]
    linarith
  have huR : |u| < R := huquarter.trans_lt (by linarith)
  have hAsmall : (4*D/R)*|u| ≤ 1/2 := by
    have hcu := mul_le_mul_of_nonneg_right (min_le_right (ρ/4) (ρ/(8*D))) hroot.le
    have hup : |u| ≤ (ρ/(8*D))*Real.sqrt M := hu.trans hcu
    calc
      _ ≤ (4*D/R)*((ρ/(8*D))*Real.sqrt M) := mul_le_mul_of_nonneg_left hup (by positivity)
      _ = 1/2 := by dsimp [R]; field_simp; ring
  have htrace' : ∀ v : ℝ, |v| < R →
      x*Real.exp (v/σ) ∈ Ioo (0:ℝ) xCritical ∧
      Complex.exp (L (v:ℂ))*A (v:ℂ)=(modelMoment g p x μ σ v:ℂ) := by
    intro v hv
    have ht := htrace v hv
    refine ⟨ht.1,ht.2.trans ?_⟩
    change Complex.exp (-(μ:ℂ)*(v:ℂ)/(σ:ℂ))*
      ((markedModel g p (inverseY (x*Real.exp (v/σ)))/markedModel g p (inverseY x):ℝ):ℂ) = _
    have he : -(μ:ℂ)*(v:ℂ)/(σ:ℂ)=((-μ*v/σ:ℝ):ℂ) := by push_cast; ring
    rw [he,←Complex.ofReal_exp]
    dsimp only [modelMoment]
    push_cast
    ring
  have htilt := (htrace' u huR).1
  refine ⟨(WP.V5.Stage1.CoefficientLaw.actual_centered_mgf_hasSum P g p x μ σ u htilt).summable,?_⟩
  let m : ℝ := modelMoment g p x μ σ u
  let f : ℝ := momentSeries P g p x μ σ u
  have hm : 0 < m := modelMoment_pos g p hs x μ σ u hx htilt
  have hf : 0 < f := momentSeries_pos P g p hp hs x μ σ u hx htilt
  have hmodel := model_chart_log_error L A R C D u m hR hC.le hD.le hLa hAa hL0 hL1 hL2 hA0 hbL hbA
    huquarter hAsmall hm (htrace' u huR).2
  have hrelg := hrel g hhH
  have hres := actual_leading_log_residual_bound P g p hp hs E hE hh hh2E hrelg x μ σ u hx htilt
  have htrue : |Real.log f-Real.log m| ≤ K*|u|/Real.sqrt M := by
    by_cases hlu : |u| ≤ 1/2
    · have hdiff := actual_small_moment_difference P g p hp hs E hE hh hh2E hrelg
        x μ σ R C D hx hR32 hC hD L A hLa hAa hL0 hA0 hbL hbA htrace' u hlu
      have hcoeffC : 4*C/R ≤ C := (div_le_iff₀ hR).mpr (by nlinarith)
      have hcoeffD : 8*D/R ≤ D := (div_le_iff₀ hR).mpr (by nlinarith)
      have hpowu : |u|^3 ≤ 1 := by
        have he := pow_le_pow_left₀ (abs_nonneg u) (show |u| ≤ 1 by linarith) 3
        simpa only [one_pow] using he
      have hmodsmall : (4*C/R)*|u|^3+(8*D/R)*|u| ≤ C+D := by
        have he1 := (mul_le_of_le_one_right (by positivity : 0 ≤ 4*C/R) hpowu).trans hcoeffC
        have he2 := (mul_le_of_le_one_right (by positivity : 0 ≤ 8*D/R) (show |u| ≤ 1 by linarith)).trans hcoeffD
        exact add_le_add he1 he2
      have hloglower : -(C+D) ≤ Real.log m := by
        have he := (abs_le.mp hmodel).1
        nlinarith [sq_nonneg u]
      have hdm : d ≤ m := (Real.exp_le_exp.mpr hloglower).trans_eq (Real.exp_log hm)
      have hhalf : |f/m-1| ≤ 1/2 := hres.1.trans ((div_le_iff₀ hh).mpr (by linarith))
      have hlog := log_difference_le_relative f m hf hm hhalf
      have hden : 2/m ≤ 2/d := div_le_div_of_nonneg_left (by norm_num) hd hdm
      have hsqrt : Real.sqrt (E/h) ≤ Real.sqrt E/Real.sqrt M := by
        rw [Real.sqrt_div hE.le]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg E) hroot (Real.sqrt_le_sqrt hMh)
      calc
        _ ≤ (2/m)*|f-m| := hlog
        _ ≤ (2/d)*(8*G*Real.sqrt (E/h)*|u|) :=
          mul_le_mul hden hdiff (abs_nonneg _) (by positivity)
        _ ≤ (2/d)*(8*G*(Real.sqrt E/Real.sqrt M)*|u|) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (abs_nonneg _)) (by positivity)
        _ = (16*G*Real.sqrt E/d)*|u|/Real.sqrt M := by ring
        _ ≤ K*|u|/Real.sqrt M := by
          apply div_le_div_of_nonneg_right _ hroot.le
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
          dsimp only [K]
          linarith
    · have huone : 1/2 ≤ |u| := le_of_not_ge hlu
      have hroot1 : 1 ≤ Real.sqrt M := by
        have he := Real.sqrt_le_sqrt hM1
        simpa only [Real.sqrt_one] using he
      have hrootM : Real.sqrt M ≤ M := by nlinarith only [hroot1,Real.sq_sqrt hMp.le]
      have hrooth : Real.sqrt M ≤ h := hrootM.trans hMh
      have hstep : 4*E/h ≤ 8*E*|u|/Real.sqrt M := by
        apply (div_le_div_iff₀ hh hroot).mpr
        have he1 := mul_le_mul_of_nonneg_left hrooth (by positivity : 0 ≤ 4*E)
        have he2 := mul_le_mul_of_nonneg_left huone (by positivity : 0 ≤ 8*E*h)
        nlinarith only [he1,he2]
      exact hres.2.trans (hstep.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith [le_of_lt (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<16) hG) (Real.sqrt_pos.mpr hE)) hd)] : 8*E ≤ K) (abs_nonneg u)) hroot.le))
  have hcoeff1 : K+8*D/ρ ≤ F := by
    dsimp only [F]
    rw [add_div]
    linarith only [div_pos (by positivity : 0 < 4*C) hρ]
  have hcoeff3 : 4*C/ρ ≤ F := by
    dsimp only [F]
    rw [add_div]
    linarith only [hK,div_pos (by positivity : 0 < 8*D) hρ]
  calc
    _ = |(Real.log f-Real.log m)+(Real.log m-u^2/2)| := by congr 1; ring
    _ ≤ |Real.log f-Real.log m|+|Real.log m-u^2/2| := abs_add_le _ _
    _ ≤ K*|u|/Real.sqrt M+((4*C/R)*|u|^3+(8*D/R)*|u|) := add_le_add htrue hmodel
    _ = ((K+8*D/ρ)*|u|+(4*C/ρ)*|u|^3)/Real.sqrt M := by dsimp only [R]; field_simp; ring
    _ ≤ (F*|u|+F*|u|^3)/Real.sqrt M := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (abs_nonneg u))
        (mul_le_mul_of_nonneg_right hcoeff3 (by positivity))) hroot.le
    _ = F/Real.sqrt M*(|u|+|u|^3) := by ring

end WP.V5.Stage1.CoefficientCLT
