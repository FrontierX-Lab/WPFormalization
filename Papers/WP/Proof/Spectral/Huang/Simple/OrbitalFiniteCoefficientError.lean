import Papers.WP.Proof.Spectral.Huang.Simple.SimpleOrbitalUniform
import Papers.WP.Proof.Spectral.Huang.Nonsimple.NonsimpleExpectedError

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

/-- Literal sum of the actual simple repetition coefficient and nonsimple
finite-record coefficient integrals. Its remaining R/T dependence is explicit. -/
def actualFiniteOrbitalCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (n R j:ℕ)(f:ℝ→ℝ)(T:ℝ) : ℝ :=
  actualSimpleCoefficient G n R j f+actualNonsimpleCoefficient G A n R j f T

/-- Full actual all-E orbital error with literal finite coefficient integrals.
All kernel, fibre, repetition, pattern/type, cutoff and expectation assembly is
proved here. Identification with the canonical kappa remains a separate task. -/
theorem actual_finite_orbital_allE {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      (∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x) →
      |huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
        ∑j∈Icc 1 R,actualFiniteOrbitalCoefficient G A n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨s,hs,hsimple⟩:=actual_simple_orbital_uniform P G
  obtain ⟨nC,hnC,hnonsimple⟩:=actual_nonsimple_expected_error G H A
  let D:=max s nC
  let C:=D+4
  have hD:8 ≤ D:=hs.trans (le_max_left _ _)
  have hC:8 ≤ C:=by dsimp [C];omega
  have hsD:s ≤ D:=le_max_left _ _
  have hnD:nC ≤ D:=le_max_right _ _
  have hDC:D ≤ C:=by dsimp [C];omega
  have hDC1:D+1 ≤ C:=by dsimp [C];omega
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hdom hN hwhole hE hcarrier hsep
  let ρ:=huangOrder R T
  let S:ℝ:=(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let V:ℝ:=((D*ρ:ℕ):ℝ)^(D*ρ)
  let W:ℝ:=((C*ρ:ℕ):ℝ)^(C*ρ)
  let M:ℝ:=E+S*V
  let M':ℝ:=E+S*W
  have hρ:1 ≤ ρ:=huang_order_pos R T
  have hS:0 ≤ S:=by dsimp [S];positivity
  have hV:0 ≤ V:=by dsimp [V];positivity
  have hM:0 ≤ M:=by dsimp [M];positivity
  have hM':0 ≤ M':=by dsimp [M',W];positivity
  have hsdom:=weaker_domain_mono s C R n g T (by omega) (hsD.trans hDC) hdom
  have hndom:=weaker_domain_mono nC C R n g T (by omega) (hnD.trans hDC) hdom
  have hsimple':=hsimple g n R f T B E hg hf hE hsdom hN hsep
  have hnonsimple':=hnonsimple g n R f T B E hg hf hndom hN hwhole hE hcarrier
  have hps:((s*ρ:ℕ):ℝ)^(s*ρ) ≤ V:=full_cost_power_mono s D ρ (by omega) hρ hsD
  have hpn:((nC*ρ:ℕ):ℝ)^(nC*ρ) ≤ V:=full_cost_power_mono nC D ρ (by omega) hρ hnD
  have hbound (c:ℕ)(hc:0 ≤ ((c*ρ:ℕ):ℝ)^(c*ρ))(hp:((c*ρ:ℕ):ℝ)^(c*ρ) ≤ V) :
      (E+S*((c*ρ:ℕ):ℝ)^(c*ρ))*((c*ρ:ℕ):ℝ)^(c*ρ)*exp (3*T)*B ≤ M*V*exp (3*T)*B:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hS)) hp hc hM) (exp_pos _).le) hf.2.1
  have hse:=hsimple'.trans (hbound s (by positivity) hps)
  have hne:=hnonsimple'.trans (hbound nC (by positivity) hpn)
  have he:huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
      ∑j∈Icc 1 R,actualFiniteOrbitalCoefficient G A n R j f T/(g:ℝ)^j =
      (huangSimpleIntegral G g n f-huangLeadingOrbital f-∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j)+
      (huangOrbitalExpectation G H g n f T-huangSimpleIntegral G g n f-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j f T/(g:ℝ)^j):=by
    unfold actualFiniteOrbitalCoefficient
    simp_rw [add_div]
    rw [sum_add_distrib]
    ring
  have hVV:2*V ≤ W:=two_cost_power_mono D C ρ (by omega) hDC1 hρ
  have hMW:M ≤ M':=add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (full_cost_power_mono D C ρ (by omega) hρ hDC) hS)
  rw [he]
  calc
    _ ≤ |huangSimpleIntegral G g n f-huangLeadingOrbital f-∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j|+
      |huangOrbitalExpectation G H g n f T-huangSimpleIntegral G g n f-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j f T/(g:ℝ)^j|:=abs_add_le _ _
    _ ≤ M*V*exp (3*T)*B+M*V*exp (3*T)*B:=add_le_add hse hne
    _ = M*(2*V)*exp (3*T)*B:=by ring
    _ ≤ M'*W*exp (3*T)*B:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hMW hVV (by positivity) hM') (exp_pos _).le) hf.2.1
    _ = _:=by rfl

end WP.V5.Spectral.RetainedProof
