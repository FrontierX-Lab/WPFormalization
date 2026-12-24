import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.NoPower
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

theorem trace_conjugate_or_inverse (Γ : Subgroup SL(2, ℝ)) (g h : Γ)
    (hrel : ∃ c : Γ, h = c * g * c⁻¹ ∨ h = c * g⁻¹ * c⁻¹) :
    Matrix.trace (h : SL(2, ℝ)).val = Matrix.trace (g : SL(2, ℝ)).val := by
  obtain ⟨c, he | he⟩ := hrel
  · rw [he]
    exact Axial.trace_conjugate (g : SL(2, ℝ)) (c : SL(2, ℝ))
  · rw [he]
    exact (Axial.trace_conjugate (g⁻¹ : Γ) (c : SL(2, ℝ))).trans
      (Axial.Uniqueness.trace_inv (g : SL(2, ℝ)))

theorem primitiveAxis_noPower (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (u : PrimitiveAxis (DeckGroup Γ) univ) :
    ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ (deckEquiv Γ).symm u.deck := by
  intro a m hm he
  apply u.primitive (deckEquiv Γ a) m hm
  have h := congrArg (deckEquiv Γ) he
  simpa only [map_pow, MulEquiv.apply_symm_apply] using h

/-- A literal subgroup loop freely homotopic in the original quotient to
ONE actual ambient primitive has a hyperbolic primitive native endpoint.
An arbitrary essential or parabolic loop would not satisfy this premise. -/
theorem exists_primitive_native_deck_lift (K Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hK : K ≤ Γ) (f : ClosedLoop (OrbitSurface K))
    (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hhom : (ClosedLoop.postcompose f (SubgroupLoops.inclusion K Γ hK)).UnorientedFreelyHomotopic
      (FreeLoops.primitiveLoop Γ u)) :
    ∃ F : C(unitInterval, ℍ), ∃ g : K,
      OrbitSurface.projection K ∘ F = f.map ∧
      F 1 = (g : SL(2, ℝ)) • F 0 ∧
      2 < |Matrix.trace (g : SL(2, ℝ)).val| ∧
      (∀ a : K, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) ∧
      (∃ c : Γ,
        Subgroup.inclusion hK g = c * (deckEquiv Γ).symm u.deck * c⁻¹ ∨
        Subgroup.inclusion hK g = c * ((deckEquiv Γ).symm u.deck)⁻¹ * c⁻¹) := by
  obtain ⟨F, g, hF, hg⟩ := FreeLoops.exists_deck_lift K f
  let i := SubgroupLoops.inclusion K Γ hK
  let gΓ : Γ := Subgroup.inclusion hK g
  let uΓ : Γ := (deckEquiv Γ).symm u.deck
  have hFG : OrbitSurface.projection Γ ∘ F = (ClosedLoop.postcompose f i).map := by
    funext t
    exact (SubgroupLoops.inclusion_projection K Γ hK (F t)).symm.trans
      (congrArg i (congrFun hF t))
  have hrel := FreeLoops.conjugateOrInverse_of_unorientedFreelyHomotopic Γ
    (FreeLoops.primitiveLoop Γ u) (ClosedLoop.postcompose f i)
    (ClosedLoop.unoriented_symm hhom) (FreeLoops.primitiveLift Γ u) F rfl hFG
    uΓ gΓ (FreeLoops.primitiveLift_endpoints Γ u) hg
  have hprimΓ := noPower_conjugate_or_inverse uΓ gΓ (primitiveAxis_noPower Γ u) hrel
  have hh : 2 < |Matrix.trace (g : SL(2, ℝ)).val| := by
    have hu := representedAxis_hyperbolic Γ u uΓ ((deckEquiv Γ).apply_symm_apply u.deck).symm
    have ht := trace_conjugate_or_inverse Γ uΓ gΓ hrel
    change 2 < |Matrix.trace (gΓ : SL(2, ℝ)).val|
    rw [ht]
    exact hu
  exact ⟨F, g, hF, hg, hh, noPower_of_map (Subgroup.inclusion hK) g hprimΓ, hrel⟩

end WP.V5.Stage1.CoreLoopPrimitive
