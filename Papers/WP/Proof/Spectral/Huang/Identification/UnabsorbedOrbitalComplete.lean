import Papers.WP.Proof.Spectral.Huang.Identification.CanonicalAllE

noncomputable section
universe u v w
namespace WP.V5.Spectral
open WP WP.External RetainedProof CriticalCountProof CoefficientIdentification Finset Real

/-- Complete exact old source extraction type. The actual canonical family is
used in both clauses. Only the original additive-domain first clause is an
independent classical input; all weaker-domain all-E extraction is proved. -/
theorem huang_classical_unabsorbed_orbital_proved {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃κ:HuangCoefficients,∃C:ℕ,8 ≤ C ∧
      (∀(g n R:ℕ)(f:ℝ→ℝ)(T B:ℝ),3 ≤ g → HuangTest f T B →
        ((C:ℝ)*(n+1:ℝ)^2+((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g) →
        huangOrbitalRemainder G H κ g n R f T ≤
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)/(g:ℝ)^(R+1)*(n+1:ℝ)^(R+2)*exp (3*T)*B) ∧
      (∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),3 ≤ g → HuangTest f T B →
        ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
        T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
        (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
          ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
            E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
        (∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x) →
        huangOrbitalRemainder G H κ g n R f T ≤
          (E+((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)/(g:ℝ)^(R+1)*(n+1:ℝ)^(R+2))*
            ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B) := by
  obtain ⟨C₁,hC₁,hall⟩:=actual_canonical_orbital_allE G H A
  let C₀:=originalExpansionConstant G H A
  have hC₀:8 ≤ C₀:=(originalExpansionConstant_spec G H A).1
  have horig:=actualLimitCoefficients_original_expansion G H A
  let C:=max C₀ C₁
  have hC:8 ≤ C:=hC₀.trans (le_max_left _ _)
  have hC₀C:C₀ ≤ C:=le_max_left _ _
  have hC₁C:C₁ ≤ C:=le_max_right _ _
  refine ⟨huangCanonicalCoefficients G H A,C,hC,?_,?_⟩
  · intro g n R f T B hg hf hdom
    have hρ:=huang_order_pos R T
    have hsmall:((C₀:ℝ)*(n+1:ℝ)^2+((C₀*huangOrder R T:ℕ):ℝ)^C₀*(n+1:ℝ)) ≤
        (C:ℝ)*(n+1:ℝ)^2+((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ):=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC₀C) (by positivity))
        (mul_le_mul_of_nonneg_right (constant_power_mono C₀ C _ (by omega) hρ hC₀C) (by positivity))
    have hh:=horig g n R f T B hg hf (hsmall.trans hdom)
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ hf.2.1
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (full_cost_power_mono C₀ C _ (by omega) hρ hC₀C) (by positivity)
  · intro g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
    have hρ:=huang_order_pos R T
    have hdom₁:=weaker_domain_mono C₁ C R n g T (by omega) hC₁C hdom
    have hh:=hall g n R f T B E hg hf hdom₁ hN hwhole hE hcarrier hsep
    have hp:=full_cost_power_mono C₁ C _ (by omega) hρ hC₁C
    have hS:0 ≤ (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1):=by positivity
    have hM:0 ≤ E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T):=by positivity
    calc
      _ ≤ (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C₁*huangOrder R T:ℕ):ℝ)^(C₁*huangOrder R T))*
          ((C₁*huangOrder R T:ℕ):ℝ)^(C₁*huangOrder R T)*exp (3*T)*B:=hh
      _ ≤ (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hS)) hp (by positivity) hM)
          (exp_pos _).le) hf.2.1
      _ = _:=by ring

end WP.V5.Spectral
