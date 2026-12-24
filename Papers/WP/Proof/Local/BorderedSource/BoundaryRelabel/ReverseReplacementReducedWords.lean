import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcNoncyclic
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters

/-! The reverse arc pair gives two reduced factors at the same actual
replacement cuff and the same common deck translation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_translate)

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The reverse factors of the literal shared arc quartet are both
outside the replacement cyclic wall group. -/
theorem actual_reversed_replacement_factors_not_cuff_powers
    (old new : PrimitiveAxis (DeckGroup Γ) univ)
    (hDistinct : Classes.classOf Γ new ≠ Classes.classOf Γ old)
    (s₀ s₁ t₀ t₁ : ℝ) (hs : s₀ < s₁) (hPeriod : s₁ < s₀+old.period)
    (b d : Γ)
    (hStart : (b : SL(2,ℝ)) • new.axis t₀ = old.axis s₀)
    (hEnd : (b : SL(2,ℝ)) • new.axis t₁ = (d : SL(2,ℝ)) • old.axis s₁) :
    let γ := d⁻¹*b
    let g := (deckEquiv Γ).symm old.deck
    let j := (deckEquiv Γ).symm new.deck
    γ⁻¹*d*γ ∉ Subgroup.zpowers j ∧
      γ⁻¹*(d⁻¹*g⁻¹)*γ ∉ Subgroup.zpowers j := by
  let γ := d⁻¹*b
  let g := (deckEquiv Γ).symm old.deck
  let j := (deckEquiv Γ).symm new.deck
  let X := γ⁻¹*d*γ
  let Y := γ⁻¹*(d⁻¹*g⁻¹)*γ
  have hB₀ : b • new.axis t₀ = old.axis s₀ := hStart
  have hB₁ : b • new.axis t₁ = d • old.axis s₁ := hEnd
  have hFrom : γ⁻¹ • old.axis s₁ = new.axis t₁ := by
    have h : γ⁻¹*d⁻¹ = b⁻¹ := by dsimp [γ]; group
    rw [← inv_smul_smul d (old.axis s₁),← mul_smul,h,← hB₁,inv_smul_smul]
  have hTo₀ : γ⁻¹ • old.axis s₀ = X • new.axis t₀ := by
    have h : γ⁻¹*b = X := by dsimp [γ,X]; group
    rw [← hB₀,← mul_smul,h]
  have hTo₁ : γ⁻¹ • old.axis (s₀+old.period) = Y⁻¹ • new.axis t₀ := by
    have h : γ⁻¹*g*b = Y⁻¹ := by dsimp [γ,g,Y]; group
    rw [← primitive_axis_translate Γ old s₀]
    change γ⁻¹ • (g • old.axis s₀) = _
    rw [← hB₀,← mul_smul,← mul_smul,h]
  change X ∉ Subgroup.zpowers j ∧ Y ∉ Subgroup.zpowers j
  refine ⟨replacement_arc_factor_not_cuff_power Γ new old hDistinct γ⁻¹ X hs.ne' hFrom hTo₀,?_⟩
  have hNC := replacement_arc_factor_not_cuff_power Γ new old hDistinct γ⁻¹ Y⁻¹ hPeriod.ne hFrom hTo₁
  exact fun hY => hNC ((Subgroup.zpowers j).inv_mem hY)

#print axioms actual_reversed_replacement_factors_not_cuff_powers

end WP.V5.BoundaryRelabelProposal
