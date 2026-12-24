import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierPatternUniform
import Papers.WP.Proof.Spectral.Huang.Classical.PatternCountClassical
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FiniteAverageRemainder
import Papers.WP.Proof.Spectral.Huang.Nonsimple.PatternScalarBudget

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup MeasureTheory Finset Real

/-- Coefficients of the literal full unordered-pattern carrier integral. -/
def actualCarrierCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n R j:ℕ)(f:ℝ→ℝ)(T:ℝ) : ℝ :=
  (k.factorial:ℝ)⁻¹*∑p:CarrierPattern k,actualPatternCoefficient G A h a k hs p n R j f T

theorem actual_carrier_type_uniform_with_weight {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hw : WeightedEdgeControl A F) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |huangCarrierIntegral G A.bordered g n h a k hs (F f) T-
        ∑j∈Icc 1 R,actualCarrierCoefficient G A h a k hs n R j (F f) T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨c,hc,hpattern⟩ := actual_carrier_pattern_uniform_with_weight G H A F hw
  let C := c+8
  have hC:8 ≤ C := by dsimp [C];omega
  refine ⟨C,hC,?_⟩
  intro g n h a k R hs f T B E hk hf hdom hm hN hE htail
  let ρ := huangOrder R T
  let S:ℝ := (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let Q₀:ℝ := E+S*((c*ρ:ℕ):ℝ)^(c*ρ)
  let Q:ℝ := E+S*((C*ρ:ℕ):ℝ)^(C*ρ)
  let V:ℝ := ((c*ρ:ℕ):ℝ)^(c*ρ)
  have hρ := huang_order_pos R T
  have hst:3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  have hb := carrier_order_budgets h a k R T hf.1 hst hm
  have hkρ:k ≤ ρ+1 := by dsimp [ρ];unfold huangOrder at *;omega
  have hdom₀ := weaker_domain_mono c C R n g T (by omega) (by dsimp [C];omega) hdom
  have hfac0:0 ≤ (k.factorial:ℝ)⁻¹ := by positivity
  have hfac1:(k.factorial:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
  have haverage := finite_average_remainder (Icc 1 R) (k.factorial:ℝ)⁻¹ (g:ℝ)
    (Q₀*V*exp (3*T)*B) hfac0 hfac1
    (fun p:CarrierPattern k=>∫y in {y:p.Edge→ℝ | ∀e,0<y e},
      edgeFibre A h a k hs p (F f) T y*actualCarrierKernel G p g n h a (p.slotLengths y))
    (fun p j=>actualPatternCoefficient G A h a k hs p n R j (F f) T)
    (fun p=>hpattern g n h a k R hs p f T B E hk hf hdom₀ hm hN hE htail)
  have hcard:(Fintype.card (CarrierPattern k):ℝ) ≤ ((k+1:ℕ):ℝ)^(2*k) := by
    exact_mod_cast classical_carrier_pattern_count k
  have hVbound : (Fintype.card (CarrierPattern k):ℝ)*V ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) :=
    (mul_le_mul_of_nonneg_right hcard (by dsimp [V];positivity)).trans
      (pattern_scalar_budget c C ρ k (by omega) (by dsimp [C];omega) hρ hkρ)
  have hS:0 ≤ S := by dsimp [S];positivity
  have hQ:0 ≤ Q := by dsimp [Q];positivity
  have hQ₀:0 ≤ Q₀ := by dsimp [Q₀];positivity
  have hQle:Q₀ ≤ Q := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (full_cost_power_mono c C ρ (by omega) hρ (by dsimp [C];omega)) hS)
  apply haverage.trans
  calc
    _ = Q₀*((Fintype.card (CarrierPattern k):ℝ)*V)*exp (3*T)*B := by ring
    _ ≤ Q*((C*ρ:ℕ):ℝ)^(C*ρ)*exp (3*T)*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hQle hVbound
        (by dsimp [V];positivity) hQ) (exp_pos _).le) hf.2.1
    _ = _ := by rfl

/-- Actual carrier-type expansion after all genuine pattern integrals and the
source 1/k! factor are assembled. This is a proved own aggregate. -/
theorem actual_carrier_type_uniform {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |huangCarrierIntegral G A.bordered g n h a k hs f T-
        ∑j∈Icc 1 R,actualCarrierCoefficient G A h a k hs n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  exact actual_carrier_type_uniform_with_weight G H A id
    (actual_weighted_fibre_integrable A)

end WP.V5.Spectral.RetainedProof
