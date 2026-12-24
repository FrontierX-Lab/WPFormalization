import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Lines
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The deck factor read by following a replacement geodesic arc and
returning along an old cuff cannot be an old-cuff power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial.PrimitiveRoots
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CoreAmbientCut

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- If the native replacement lift starts on a chosen old lift, its
other endpoint cannot differ from another point on that old lift by a
power of the original cuff generator. This is the reducedness test for
the actual two sides of the move. -/
theorem replacement_arc_factor_not_cuff_power
    (old new : PrimitiveAxis (DeckGroup Γ) univ)
    (hDistinct : Classes.classOf Γ old ≠ Classes.classOf Γ new) (b d : Γ)
    {s₀ s₁ t₀ t₁ : ℝ} (hNe : s₀ ≠ s₁)
    (hStart : (b : SL(2, ℝ)) • new.axis s₀ = old.axis t₀)
    (hEnd : (b : SL(2, ℝ)) • new.axis s₁ = (d : SL(2, ℝ)) • old.axis t₁) :
    d ∉ Subgroup.zpowers ((deckEquiv Γ).symm old.deck) := by
  let g := (deckEquiv Γ).symm old.deck
  have hDeck : old.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply old.deck).symm
  have hTranslate (x : ℝ) : (g : SL(2, ℝ)) • old.axis x = old.axis (x+old.period) := by
    have h := old.translates x
    rwa [hDeck,deckEquiv_apply] at h
  intro hd
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hd
  have hEnd' : (b : SL(2, ℝ)) • new.axis s₁ = old.axis (t₁ + (m : ℝ)*old.period) := by
    rw [hEnd,← hm,Subgroup.coe_zpow]
    exact zpow_smul_axis _ _ _ hTranslate m t₁
  exact hDistinct (class_eq_of_translated_axis Γ old new b
    (translated_axis_subset_of_two_contacts Γ old new b hNe hStart hEnd'))

#print axioms replacement_arc_factor_not_cuff_power

end WP.V5.BoundaryRelabelProposal
