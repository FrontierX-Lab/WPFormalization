import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.ParabolicRoot
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

/-! Literal transport of an actual native geodesic once around its old
simple boundary representative in the original full surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration

/-- A native wall possessing a simple once-traversed original representative
has its full period in the ambient primitive class. The primitive axis keeps
the same upstairs points, parameter origin, orientation and period. -/
theorem ambient_primitive_axis_of_native_old_boundary
    (H K : Subgroup SL(2, ℝ)) [IsCancelSMul H ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]
    (hHK : H ≤ K) (u : PrimitiveAxis (DeckGroup H) univ)
    (f : ClosedLoop (OrbitSurface K)) (hf : f.Simple)
    (hHom : (ClosedLoop.postcompose (primitiveLoop H u)
      (SubgroupLoops.inclusion H K hHK)).UnorientedFreelyHomotopic f) :
    ∃ v : PrimitiveAxis (DeckGroup K) univ,
      v.axis = u.axis ∧ v.period = u.period ∧
      (primitiveLoop K v).UnorientedFreelyHomotopic f := by
  let L := ClosedLoop.postcompose (primitiveLoop H u) (SubgroupLoops.inclusion H K hHK)
  let F := primitiveLift H u
  let a := (deckEquiv H).symm u.deck
  let γ : K := Subgroup.inclusion hHK a
  have hDeck : u.deck = deckEquiv H a := ((deckEquiv H).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic H u a hDeck
  have hF : OrbitSurface.projection K ∘ F = L.map := rfl
  have hend : F 1 = (γ : SL(2, ℝ)) • F 0 := primitiveLift_endpoints H u
  have hPosL := positiveHomotopyLength_of_hyperbolic_lift K L F hF γ hend hγ
  have hPos := positiveHomotopyLength_of_unorientedFreelyHomotopic L f hPosL hHom
  obtain ⟨G, δ, hG, hδend, hδ⟩ := exists_hyperbolic_deck_lift_of_positiveHomotopyLength K f hPos
  have hδprim := primitive_of_simple_hyperbolic_lift K f hf G (congrFun hG) δ hδend hδ
  have hPrim : ∀ d : K, ∀ m : ℕ, 2 ≤ m → d ^ m ≠ γ := by
    obtain ⟨c, hc | hc⟩ := conjugateOrInverse_of_unorientedFreelyHomotopic K L f
      hHom F G hF hG γ δ hend hδend
    · have hp := primitive_of_conjugate c⁻¹ δ hδprim
      have he : c⁻¹ * δ * (c⁻¹)⁻¹ = γ := by rw [hc]; group
      rwa [he] at hp
    · have hp := primitive_of_conjugate c⁻¹ δ hδprim
      have he : c⁻¹ * δ * (c⁻¹)⁻¹ = γ⁻¹ := by rw [hc]; group
      rw [he] at hp
      simpa only [inv_inv] using WP.Geometry.HyperbolicCusps.primitive_inverse γ⁻¹ hp
  let v : PrimitiveAxis (DeckGroup K) univ :=
    { deck := deckEquiv K γ
      axis := u.axis
      isometry := u.isometry
      period := u.period
      period_pos := u.period_pos
      translates := fun t => by
        rw [deckEquiv_apply]
        have h := u.translates t
        rw [hDeck, deckEquiv_apply] at h
        exact h
      in_domain := u.in_domain
      primitive := by
        intro d m hm h
        apply hPrim ((deckEquiv K).symm d) m hm
        simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg (deckEquiv K).symm h }
  exact ⟨v, rfl, rfl, hHom⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
