import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeUniform
import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeBudget

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup MeasureTheory Finset Real

/-- Literal finite sum of actual genus-independent coefficient integrals. The
support cutoff is explicit until it is identified with canonical coefficients. -/
def actualNonsimpleCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (n R j:ℕ)(f:ℝ→ℝ)(T:ℝ) : ℝ :=
  ∑q:HuangCarrierTypes T,actualCarrierCoefficient G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 n R j f T

theorem actual_nonsimple_orbital_expansion_with_weight {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hw : WeightedEdgeControl A F) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |(∑q:HuangCarrierTypes T,huangCarrierIntegral G A.bordered g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 (F f) T)-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j (F f) T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨c,hc,hcarrier⟩ := actual_carrier_type_uniform_with_weight G H A F hw
  let C := c+8
  have hC:8 ≤ C := by dsimp [C];omega
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hf hdom hN hE htail
  let ρ := huangOrder R T
  let S:ℝ := (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let Q₀:ℝ := E+S*((c*ρ:ℕ):ℝ)^(c*ρ)
  let Q:ℝ := E+S*((C*ρ:ℕ):ℝ)^(C*ρ)
  let V:ℝ := ((c*ρ:ℕ):ℝ)^(c*ρ)
  have hρ := huang_order_pos R T
  have hdom₀ := weaker_domain_mono c C R n g T (by omega) (by dsimp [C];omega) hdom
  have haverage := finite_average_remainder (Icc 1 R) (1:ℝ) (g:ℝ) (Q₀*V*exp (3*T)*B)
    (by norm_num) (by norm_num)
    (fun q:HuangCarrierTypes T=>huangCarrierIntegral G A.bordered g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 (F f) T)
    (fun q j=>actualCarrierCoefficient G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 n R j (F f) T)
    (fun q=>hcarrier g n q.val.1 q.val.2.1 q.val.2.2 R q.property.2.1 f T B E q.property.1 hf
      hdom₀ q.property.2.2 hN hE (htail _ _ _ q.property.1 q.property.2.1 q.property.2.2))
  simp only [one_mul] at haverage
  have hcard:(Fintype.card (HuangCarrierTypes T):ℝ) ≤ ((⌊2*T/Real.pi⌋₊+3:ℕ):ℝ)^3 := by
    exact_mod_cast carrier_type_card_bound T
  have hVbound:(Fintype.card (HuangCarrierTypes T):ℝ)*V ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) :=
    (mul_le_mul_of_nonneg_right hcard (by dsimp [V];positivity)).trans
      (carrier_type_scalar_budget c C ρ _ (by omega) (by dsimp [C];omega) hρ (carrier_support_floor_le_order R T hf.1))
  have hS:0 ≤ S := by dsimp [S];positivity
  have hQ:0 ≤ Q := by dsimp [Q];positivity
  have hQle:Q₀ ≤ Q := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (full_cost_power_mono c C ρ (by omega) hρ (by dsimp [C];omega)) hS)
  apply haverage.trans
  calc
    _ = Q₀*((Fintype.card (HuangCarrierTypes T):ℝ)*V)*exp (3*T)*B := by ring
    _ ≤ Q*((C*ρ:ℕ):ℝ)^(C*ρ)*exp (3*T)*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hQle hVbound
        (by dsimp [V];positivity) hQ) (exp_pos _).le) hf.2.1
    _ = _ := by rfl

/-- Full actual nonsimple finite exhaustion: every pattern, every carrier type,
label factorial and edge integral is assembled on the source weaker linear
domain. Canonical kappa identification and the simple part remain separate. -/
theorem actual_nonsimple_orbital_expansion {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
        ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
          E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |(∑q:HuangCarrierTypes T,huangCarrierIntegral G A.bordered g n q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 f T)-
        ∑j∈Icc 1 R,actualNonsimpleCoefficient G A n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  exact actual_nonsimple_orbital_expansion_with_weight G H A id
    (actual_weighted_fibre_integrable A)

end WP.V5.Spectral.RetainedProof
