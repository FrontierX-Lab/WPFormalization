import Papers.WP.Proof.HigherOrder.V5EndpointFirstMarkedPure
import Papers.WP.Proof.Analysis.V5EndpointFirstQuotient

noncomputable section
namespace WP.HigherOrder.V5

lemma actual_model_endpoint_quotient (P : PsiTheory) (g p : ℕ) (hg : 2 ≤ g)
    (hpure : actualPureEndpointC P g p ≠ 0) :
    model g (List.replicate p 0) y₀/
      (Real.Gamma (complexity g p:ℝ)/(4:ℝ)^g*
        Real.rpow (2/15:ℝ) (-(complexity g p:ℝ))/
        Real.sqrt (2*Real.pi*(complexity g p:ℝ)*(15/4:ℝ))) =
      exactEndpoint P g p/actualPureEndpointC P g p := by
  let h : ℝ := complexity g p
  have hh : 0 < h := by dsimp [h];exact_mod_cast (show 0 < complexity g p by unfold complexity;omega)
  have hrel : actualPureEndpointC P g p =
      Real.pi*(normalized P g (List.replicate p 0) y₀/model g (List.replicate p 0) y₀) := by
    rw [actualPureEndpointC,←endpoint_normalization P g p hg,ratio]
  have hn : normalized P g (List.replicate p 0) y₀ ≠ 0 := by
    intro hz
    apply hpure
    rw [hrel,hz,zero_div,mul_zero]
  have hm : model g (List.replicate p 0) y₀ ≠ 0 := by
    intro hz
    apply hpure
    rw [hrel,hz,div_zero,mul_zero]
  have hpow : Real.rpow (2/15:ℝ) (-h) = (15/2:ℝ)^(complexity g p) := by
    dsimp [h]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2/15),Real.rpow_natCast,←inv_pow]
    norm_num
  have hsqrt : Real.sqrt ((2/15:ℝ)/(Real.pi*h)) =
      (Real.sqrt (2*Real.pi*h*(15/4:ℝ)))⁻¹ := by
    rw [←Real.sqrt_inv]
    congr 1
    field_simp
    ring
  unfold exactEndpoint
  rw [hrel,hpow]
  change model g (List.replicate p 0) y₀ /
      (Real.Gamma h/(4:ℝ)^g*(15/2:ℝ)^(complexity g p)/Real.sqrt (2*Real.pi*h*(15/4:ℝ))) =
    (Real.pi*normalized P g (List.replicate p 0) y₀ /
      (Real.Gamma h/(4:ℝ)^g*(15/2:ℝ)^(complexity g p)*Real.sqrt ((2/15:ℝ)/(Real.pi*h)))) /
    (Real.pi*(normalized P g (List.replicate p 0) y₀/model g (List.replicate p 0) y₀))
  rw [hsqrt]
  field_simp [hn,hm,Real.pi_pos.ne']

lemma harmonic_model_first_correction (P : PsiTheory) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      let h : ℝ := complexity g p
      |model g (List.replicate p 0) y₀/
          (Real.Gamma h/(4:ℝ)^g*Real.rpow (2/15:ℝ) (-h)/
            Real.sqrt (2*Real.pi*h*(15/4:ℝ)))-
        (1+(-(p:ℝ)^2/30+4*(p:ℝ)/15-19/180)/h)| ≤ C/h^2 := by
  obtain ⟨C,hC,GC,hGC,herrC⟩ := pureC_marked_first_correction P p
  obtain ⟨D,hD,GD,hGD,herrD⟩ := exactEndpoint_first_error P p
  let a : ℝ := firstEndpointConstant p
  let b : ℝ := pureEndpointFirstCoefficient p
  let E : ℝ := 2*(D+(1+|a-b|)*C+|a-b| *|b|)
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(|b|+C))
  refine ⟨E,hE,max GC (max GD N),by omega,?_⟩
  intro g hg
  have hgC : GC ≤ g := (le_max_left _ _).trans hg
  have hgD : GD ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgN : N ≤ g := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have hg2 : 2 ≤ g := hGC.trans hgC
  let h : ℝ := complexity g p
  have hgh : (g:ℝ) ≤ h := by dsimp [h];exact_mod_cast (show g ≤ complexity g p by unfold complexity;omega)
  have hh : 1 ≤ h := by
    have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg2
    linarith
  have hh0 : 0 < h := by linarith
  have hlarge : 2*(|b|+C) ≤ h := hN.trans ((by exact_mod_cast hgN : (N:ℝ) ≤ g).trans hgh)
  have hc : |actualPureEndpointC P g p-(1+b/h)| ≤ C/h^2 := herrC g hgC
  have hdiff : |actualPureEndpointC P g p-1| ≤ (|b|+C)/h := by
    calc
      _ ≤ |actualPureEndpointC P g p-(1+b/h)|+|(1+b/h)-1| := abs_sub_le _ _ _
      _ ≤ C/h^2+|b|/h := by rw [add_sub_cancel_left,abs_div,abs_of_pos hh0];exact add_le_add hc le_rfl
      _ ≤ C/h+|b|/h := by gcongr; nlinarith
      _ = _ := by ring
  have hhalf : 1/2 ≤ actualPureEndpointC P g p := by
    have hupper : (|b|+C)/h ≤ 1/2 := (div_le_iff₀ hh0).2 (by linarith)
    have hlow := (abs_le.mp (hdiff.trans hupper)).1
    linarith
  have he := Analysis.V5.unit_first_order_quotient a b (exactEndpoint P g p)
    (actualPureEndpointC P g p) D C h hD.le hC.le hh hhalf (herrD g hgD) hc
  rw [←actual_model_endpoint_quotient P g p hg2 (by linarith)] at he
  convert he using 1
  dsimp [a,b,firstEndpointConstant,pureEndpointFirstCoefficient]
  congr 1
  ring

end WP.HigherOrder.V5
