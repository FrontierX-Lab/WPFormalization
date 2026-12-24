import Papers.WP.Proof.Volumes.V5ActualDerivativeError
import Papers.WP.Proof.Volumes.UniformLeadingGaussianCharts

/-! Genuine finite-genus components of TL38 and the existence part of QL2.
No CLT, uniform logarithmic-MGF error, or normalized-radius result is assumed. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientLaw
open WP Set Filter MeasureTheory
open scoped Topology

theorem coefficient_central_limit_finite_genus_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ x ∈ Ioo (0:ℝ) xCritical,
        |euler (fun z => Real.log (markedF P g p z)) x-(complexity g p:ℝ)*Psi x| ≤ C*Psi x) ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, ∀ u : ℝ,
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical →
        Real.log (∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-h*Psi x)/σ)) =
          ∫ s in (0:ℝ)..(u/σ),
            h*Psi (x*Real.exp s)-h*Psi x+
              (euler (fun z => Real.log (markedF P g p z)) (x*Real.exp s)-h*Psi (x*Real.exp s))) := by
  obtain ⟨C,hC,G,hG,hbound⟩ := actual_log_derivative_error_bound P p hp
  refine ⟨C,hC,G,hG,?_⟩
  intro g hg
  refine ⟨hbound g hg,?_⟩
  intro x hx u h σ htilt
  have hs : Stable g p := by have hg2 := hG.trans hg; unfold Stable; omega
  rw [actual_centered_mgf_integral P g p hp hs x (h*Psi x) σ u hx htilt]
  congr 1
  funext s
  ring

theorem real_mgf_summability_window_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c M₀ : ℝ, 0 < c ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ u : ℝ, |u| ≤ c*Real.sqrt M →
        x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical ∧
        Summable (fun k : ℕ => cuspMass P g p k x*Real.exp (u*((k:ℝ)-μ)/σ)) := by
  obtain ⟨ρ,C,D,hρ,_,_,hcharts⟩ := uniform_actual_leading_gaussian_charts P p hp
  refine ⟨ρ/2,1,by positivity,by norm_num,?_⟩
  intro g hs x hx h μ σ M hM u hu
  have hm : 0 < M := by linarith
  have hh : 0 < h := hm.trans_le (min_le_left _ _)
  obtain ⟨⟨L,A,_,_,_,_,_,_,_,_,htrace⟩,_⟩ := hcharts g hs hh x hx hm
  have hwindow : |u| < ρ*Real.sqrt M := by
    have hr : 0 < ρ*Real.sqrt M := mul_pos hρ (Real.sqrt_pos.mpr hm)
    nlinarith
  have htilt := (htrace u hwindow).1
  refine ⟨htilt,?_⟩
  exact (actual_centered_mgf_hasSum P g p x μ σ u htilt).summable

end WP.V5.Stage1.CoefficientLaw
