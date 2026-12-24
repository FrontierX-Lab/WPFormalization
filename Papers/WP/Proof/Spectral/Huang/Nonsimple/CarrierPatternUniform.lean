import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierPatternExpansion
import Papers.WP.Proof.Spectral.Huang.Nonsimple.EdgeScalarBudget

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup MeasureTheory Finset Real

theorem actual_carrier_pattern_uniform_with_weight {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hw : WeightedEdgeControl A F) :
    ∃C:ℕ,8 ≤ C ∧
      ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |(∫y in {y:p.Edge→ℝ | ∀e,0<y e},
          edgeFibre A h a k hs p (F f) T y*actualCarrierKernel G p g n h a (p.slotLengths y))-
        ∑j∈Icc 1 R,actualPatternCoefficient G A h a k hs p n R j (F f) T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  obtain ⟨K,hK,C₀,hC₀,hpattern⟩ := actual_carrier_pattern_expansion_with_weight G H A F hw
  obtain ⟨D,hD,hscalar⟩ := edge_support_scalar_budget K hK
  let C := max C₀ D
  have hC : 8 ≤ C := hC₀.trans (le_max_left _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hDC : D ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro g n h a k R hs p f T B E hk hf hdom hm hN hE htail
  let ρ := huangOrder R T
  let S:ℝ := (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let Q₀:ℝ := E+S*((C₀*ρ:ℕ):ℝ)^(C₀*ρ)
  let Q:ℝ := E+S*((C*ρ:ℕ):ℝ)^(C*ρ)
  let V:ℝ := K*(carrierComplexity h a k:ℝ)*(1+T)*(1+2*T)^(2*ρ)*(2*T)^(Fintype.card p.Edge)
  have hT := hf.1
  have hB := hf.2.1
  have hρ : 1 ≤ ρ := huang_order_pos R T
  have hst : 3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  have hbud := carrier_order_budgets h a k R T hT hst hm
  have hρceil : ⌈T⌉₊ ≤ ρ := by dsimp [ρ];unfold huangOrder;omega
  have hTρ : T ≤ ρ := (Nat.le_ceil T).trans (Nat.cast_le.mpr hρceil)
  have hmρ : carrierComplexity h a k ≤ ρ := hbud.1.trans hρceil
  have heρ : Fintype.card p.Edge ≤ ρ+1 := by
    have he := actual_edge_card_le p
    have hb := hbud.2.2.1
    dsimp [ρ]
    unfold huangOrder
    omega
  have hV := hscalar ρ (carrierComplexity h a k) (Fintype.card p.Edge) T hρ hT hTρ hmρ heρ
  have hDCpow := full_cost_power_mono D C ρ (by omega) hρ hDC
  have hVbound : V ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) := hV.trans hDCpow
  have hdom₀ := weaker_domain_mono C₀ C R n g T (by omega) hC₀C hdom
  have hmain := hpattern g n h a k R hs p f T B E hk hf hdom₀ hm hN hE htail
  have hS : 0 ≤ S := by dsimp [S];positivity
  have hQ : 0 ≤ Q := by dsimp [Q];positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀];positivity
  have hK0 : 0 ≤ K := by linarith
  have hV0 : 0 ≤ V := by dsimp [V];positivity
  have hQle : Q₀ ≤ Q := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (full_cost_power_mono C₀ C ρ (by omega) hρ hC₀C) hS)
  have hexp : exp T*exp (2*T)=exp (3*T) := by rw [←exp_add];congr 1;ring
  apply hmain.trans
  calc
    _ = Q₀*V*(exp T*exp (2*T))*B := by dsimp [Q₀,S,V,ρ];ring
    _ = Q₀*V*exp (3*T)*B := by rw [hexp]
    _ ≤ Q*((C*ρ:ℕ):ℝ)^(C*ρ)*exp (3*T)*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hQle hVbound hV0 hQ) (exp_pos _).le) hB
    _ = _ := by rfl

/-- Actual single-pattern integral expansion, with all intrinsic fibre, support
volume and edge costs absorbed into the source uniform order constant. -/
theorem actual_carrier_pattern_uniform {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H) :
    ∃C:ℕ,8 ≤ C ∧
      ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |(∫y in {y:p.Edge→ℝ | ∀e,0<y e},
          edgeFibre A h a k hs p f T y*actualCarrierKernel G p g n h a (p.slotLengths y))-
        ∑j∈Icc 1 R,actualPatternCoefficient G A h a k hs p n R j f T/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
          ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*exp (3*T)*B := by
  exact actual_carrier_pattern_uniform_with_weight G H A id
    (actual_weighted_fibre_integrable A)

end WP.V5.Spectral.RetainedProof
