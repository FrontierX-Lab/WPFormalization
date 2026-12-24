import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.Endpoint
import Papers.WP.Proof.Geometry.ConvexDomainPrimitiveClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

/-- A subgroup loop representing ONE ambient primitive is represented ONCE
by a genuine native primitive axis. Both unoriented deck branches are retained. -/
theorem exists_native_primitive_loop (K Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hK : K ≤ Γ) (f : ClosedLoop (OrbitSurface K))
    (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hhom : (ClosedLoop.postcompose f (SubgroupLoops.inclusion K Γ hK)).UnorientedFreelyHomotopic
      (FreeLoops.primitiveLoop Γ u)) :
    ∃ v : PrimitiveAxis (DeckGroup K) univ,
      f.FreelyHomotopic (FreeLoops.primitiveLoop K v) ∧
      (∃ c : Γ,
        Subgroup.inclusion hK ((deckEquiv K).symm v.deck) =
          c * (deckEquiv Γ).symm u.deck * c⁻¹ ∨
        Subgroup.inclusion hK ((deckEquiv K).symm v.deck) =
          c * ((deckEquiv Γ).symm u.deck)⁻¹ * c⁻¹) := by
  obtain ⟨F, g, hF, hg, hhyper, hprimitive, hrel⟩ :=
    exists_primitive_native_deck_lift K Γ hK f u hhom
  refine ⟨primitiveAxis K g hhyper hprimitive,
    FreeLoops.freelyHomotopic_primitiveLoop_of_lift K f F hF g hg hhyper hprimitive, ?_⟩
  simpa only [primitiveAxis, MulEquiv.symm_apply_apply] using hrel

/-- The represented native line lies in EVERY nonempty closed invariant
convex domain. This is the proved geometric axis-containment theorem, not
a new core-membership field. -/
theorem exists_native_primitive_loop_in_domain (K Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hK : K ≤ Γ) (C : Set ℍ) (hi : Invariant K C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hne : C.Nonempty)
    (f : ClosedLoop (OrbitSurface K)) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hhom : (ClosedLoop.postcompose f (SubgroupLoops.inclusion K Γ hK)).UnorientedFreelyHomotopic
      (FreeLoops.primitiveLoop Γ u)) :
    ∃ v : PrimitiveAxis (DeckGroup K) C,
      f.FreelyHomotopic (FreeLoops.primitiveLoop K (forgetAxis K C v)) ∧
      (∃ c : Γ,
        Subgroup.inclusion hK ((deckEquiv K).symm v.deck) =
          c * (deckEquiv Γ).symm u.deck * c⁻¹ ∨
        Subgroup.inclusion hK ((deckEquiv K).symm v.deck) =
          c * ((deckEquiv Γ).symm u.deck)⁻¹ * c⁻¹) := by
  obtain ⟨v, hv, hr⟩ := exists_native_primitive_loop K Γ hK f u hhom
  exact ⟨restrictAxis K C hi hc hconv hne v, hv, hr⟩

end WP.V5.Stage1.CoreLoopPrimitive
