import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalSeries

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RetainedProof CriticalCountProof Filter Finset Real
open scoped Topology

/-- The independently scoped original additive-domain theorem gives a fixed-n
remainder for the actual canonical expectation-limit family at the SAME test
and support cutoff. No new all-E bound is assumed here. -/
theorem actual_limit_orbital_fixed_remainder {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (n R:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    ∃D:ℝ,0<D ∧ ∃g₀:ℕ,∀g≥g₀,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),limitOrbitalSeries G H n f j/(g:ℝ)^j| ≤
        D/(g:ℝ)^(R+1) := by
  let C:=originalExpansionConstant G H A
  have hOriginal:=actualLimitCoefficients_original_expansion G H A
  let ρ:=huangOrder R T
  let threshold:ℝ:=(C:ℝ)*(n+1:ℝ)^2+((C*ρ:ℕ):ℝ)^C*(n+1:ℝ)
  let D:ℝ:=((C*ρ:ℕ):ℝ)^(C*ρ)*(n+1:ℝ)^(R+2)*exp (3*T)*B
  have hB:=hf.2.1
  have hD:0 ≤ D:=by dsimp [D];positivity
  have hdom:∀ᶠg:ℕ in atTop,threshold ≤ (g:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  have he:∀ᶠg:ℕ in atTop,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),limitOrbitalSeries G H n f j/(g:ℝ)^j| ≤
        (D+1)/(g:ℝ)^(R+1):=by
    filter_upwards [hdom,eventually_ge_atTop (3:ℕ)] with g hd hg
    have hh:=hOriginal g n R f T B hg hf hd
    refine ⟨by exact_mod_cast (show 0<g by omega),?_⟩
    rw [limit_orbital_series_sum]
    calc
      _ = huangOrbitalRemainder G H (actualLimitCoefficients G H) g n R f T:=by
        unfold huangOrbitalRemainder
        congr 1
        ring
      _ ≤ ((C*ρ:ℕ):ℝ)^(C*ρ)/(g:ℝ)^(R+1)*(n+1:ℝ)^(R+2)*exp (3*T)*B:=hh
      _ = D/(g:ℝ)^(R+1):=by dsimp [D];ring
      _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g₀,hg₀⟩:=eventually_atTop.mp he
  exact ⟨D+1,by positivity,g₀,hg₀⟩

end WP.V5.Spectral.CoefficientIdentification
