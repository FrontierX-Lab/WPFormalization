import Papers.WP.Proof.Geometry.ActualConjugateSurfaceInvariants
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! An actual geodesic in a normalized SL frame is the same simple
geodesic in the original surface, with exactly the original length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicCollar PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (A : SL(2, ℝ))

local notation "H" => conjugatedGroup Γ A
local instance : DiscreteTopology H := conjugatedGroup_discrete Γ A
local instance : IsCancelSMul H ℍ := conjugatedGroup_free Γ A

private def frameDeckEquiv : DeckGroup H ≃* DeckGroup Γ :=
  (deckEquiv H).symm.trans ((toFrameEquiv Γ A).symm.trans (deckEquiv Γ))

private theorem frameDeckEquiv_action (g : DeckGroup H) (z : ℍ) :
    (frameDeckEquiv Γ A g).val (A • z) = A • g.val z := by
  change (deckEquiv Γ ((toFrameEquiv Γ A).symm ((deckEquiv H).symm g))).val (A • z) = _
  rw [deckEquiv_apply,original_action_in_frame,← deckEquiv_apply,(deckEquiv H).apply_symm_apply]

private def originalAxisOfFramed (u : PrimitiveAxis (DeckGroup H) univ) :
    PrimitiveAxis (DeckGroup Γ) univ where
  deck := frameDeckEquiv Γ A u.deck
  axis t := A • u.axis t
  isometry := (isometry_smul ℍ A).comp u.isometry
  period := u.period
  period_pos := u.period_pos
  translates t := by rw [frameDeckEquiv_action,u.translates]
  in_domain _ := mem_univ _
  primitive δ m hm he := by
    obtain ⟨δ,rfl⟩ := (frameDeckEquiv Γ A).surjective δ
    apply u.primitive δ m hm
    exact (frameDeckEquiv Γ A).injective ((map_pow _ _ _).trans he)

/-- The original representative of a transported simple cuff has the
same length and the same full simple primitive period. -/
theorem exists_original_simple_cuff_of_framed_simple_cuff (c : Classes.Primitive H)
    (hc : InjOn (OrbitSurface.projection H ∘ (Classes.representative H c).axis)
      (Ico 0 (Classes.length H c))) :
    ∃ b : Classes.Primitive Γ, Classes.length Γ b = Classes.length H c ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) := by
  let u := Classes.representative H c
  let v := originalAxisOfFramed Γ A u
  let b := Classes.classOf Γ v
  have hSimple : InjOn (OrbitSurface.projection Γ ∘ v.axis) (Ico 0 v.period) := by
    intro t ht s hs he
    change OrbitSurface.projection Γ (A • u.axis t) =
      OrbitSurface.projection Γ (A • u.axis s) at he
    obtain ⟨δ,hδ⟩ := (projection_eq_iff_deck Γ _ _).mp he
    obtain ⟨δ,rfl⟩ := (frameDeckEquiv Γ A).surjective δ
    rw [frameDeckEquiv_action] at hδ
    exact hc ht hs ((projection_eq_iff_deck H _ _).mpr ⟨δ,(isometry_smul ℍ A).injective hδ⟩)
  have hRel : conjugateOrInverse v.deck (Classes.representative Γ b).deck :=
    (Classes.class_eq_iff Γ _ _).mp (Classes.class_representative Γ b).symm
  exact ⟨b,Classes.length_classOf Γ v,
    (rawAxis_injOn_iff_of_relation Γ v (Classes.representative Γ b) hRel).mp hSimple⟩

end WP.Geometry.HyperbolicCusps
