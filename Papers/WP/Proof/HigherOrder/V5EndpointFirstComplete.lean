import Papers.WP.Proof.HigherOrder.V5EndpointFirstHarmonic

noncomputable section
namespace WP.HigherOrder.V5

theorem endpoint_first_correction_proved (P : PsiTheory) :
    jumpCoefficient 1 = -1/8 ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-(1-2/(9*(g:ℝ)))| ≤ C/(g:ℝ)^2) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧
      ∀ g : ℕ, G ≤ g →
        let h : ℝ := complexity g p
        let m := dimension g p
        |Real.pi*pureC P g (List.replicate p 0 ++ List.replicate m 2)-
          (1+((p:ℝ)*(5-(p:ℝ))/15-4/9)/h)| ≤ C/h^2 ∧
        |model g (List.replicate p 0) y₀/
          (Real.Gamma h/(4:ℝ)^g*Real.rpow (2/15:ℝ) (-h)/
            Real.sqrt (2*Real.pi*h*(15/4:ℝ)))-
          (1+(-(p:ℝ)^2/30+4*(p:ℝ)/15-19/180)/h)| ≤ C/h^2 ∧
        |exactEndpoint P g p-(1+firstEndpointConstant p/h)| ≤ C/h^2) := by
  refine ⟨jumpCoefficient_one,pureC_twos_first_correction P,?_⟩
  intro p _hp
  obtain ⟨C,hC,GC,hGC,hpure⟩ := pureC_marked_first_correction P p
  obtain ⟨D,hD,GD,hGD,hmodel⟩ := harmonic_model_first_correction P p
  obtain ⟨E,hE,GE,hGE,hendpoint⟩ := exactEndpoint_first_error P p
  refine ⟨C+D+E,by positivity,max GC (max GD GE),by omega,?_⟩
  intro g hg
  have hgC : GC ≤ g := (le_max_left _ _).trans hg
  have hgD : GD ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgE : GE ≤ g := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  refine ⟨?_,?_,?_⟩
  · exact (hpure g hgC).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (hmodel g hgD).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (hendpoint g hgE).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

end WP.HigherOrder.V5
