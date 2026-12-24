import Papers.WP.Proof.Geometry.HyperbolicFreeLoops

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

/-- Reversing the literal original ClosedLoop parameter preserves its actual
metric variation, including the value infinity. -/
theorem reverse_length {X : Type*} [MetricSpace X] (f : ClosedLoop X) :
    f.reverse.length = f.length := by
  change eVariationOn (f.map ∘ unitInterval.symm) univ = eVariationOn f.map univ
  rw [eVariationOn.comp_eq_of_antitoneOn _ _ (unitInterval.strictAnti_symm.antitone.antitoneOn univ)]
  rw [Set.image_univ, unitInterval.symm_bijective.surjective.range_eq]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The lower bound covers both orientations in the original free-homotopy
definition, with no regularity or finite-length assumption on the loop. -/
theorem translationLength_le_unorientedFreelyHomotopic_length
    (f g : ClosedLoop (OrbitSurface Γ)) (h : f.UnorientedFreelyHomotopic g)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ENNReal.ofReal (translationLength γ) ≤ g.length := by
  rcases h with h | h
  · exact translationLength_le_freelyHomotopic_length Γ f g h F hF γ hγ
  · simpa only [reverse_length] using
      translationLength_le_freelyHomotopic_length Γ f g.reverse h F hF γ hγ

/-- The actual primitive axis, traversed once on the original unit interval. -/
def primitiveLift (u : PrimitiveAxis (DeckGroup Γ) univ) : C(unitInterval, ℍ) :=
  ⟨fun t => u.axis ((t : ℝ) * u.period), u.isometry.continuous.comp (by fun_prop)⟩

omit [DiscreteTopology Γ] in
theorem primitiveLift_endpoints (u : PrimitiveAxis (DeckGroup Γ) univ) :
    primitiveLift Γ u 1 =
      (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ)) • primitiveLift Γ u 0 := by
  have h := u.translates 0
  have hd : u.deck = deckEquiv Γ ((deckEquiv Γ).symm u.deck) :=
    ((deckEquiv Γ).apply_symm_apply u.deck).symm
  rw [hd, deckEquiv_apply] at h
  simpa [primitiveLift] using h.symm

/-- A literal value of the original ClosedLoop type on the already fixed
OrbitSurface, using the actual quotient projection. -/
def primitiveLoop (u : PrimitiveAxis (DeckGroup Γ) univ) : ClosedLoop (OrbitSurface Γ) where
  map := ⟨OrbitSurface.projection Γ ∘ primitiveLift Γ u,
    (OrbitSurface.continuous_projection Γ).comp (primitiveLift Γ u).continuous⟩
  closed := by
    change OrbitSurface.projection Γ (primitiveLift Γ u 0) =
      OrbitSurface.projection Γ (primitiveLift Γ u 1)
    rw [primitiveLift_endpoints]
    exact (OrbitSurface.projection_smul Γ ((deckEquiv Γ).symm u.deck) _).symm

/-- The period of the actual original primitive axis is a lower bound for
every continuous unoriented freely homotopic original ClosedLoop. -/
theorem primitiveLoop_length_minimal (u : PrimitiveAxis (DeckGroup Γ) univ)
    (f : ClosedLoop (OrbitSurface Γ)) (h : (primitiveLoop Γ u).UnorientedFreelyHomotopic f) :
    ENNReal.ofReal u.period ≤ f.length := by
  have hp := representedAxis_period_eq Γ u ((deckEquiv Γ).symm u.deck)
    ((deckEquiv Γ).apply_symm_apply u.deck).symm
  rw [hp]
  exact translationLength_le_unorientedFreelyHomotopic_length Γ (primitiveLoop Γ u) f h
    (primitiveLift Γ u) rfl ((deckEquiv Γ).symm u.deck) (primitiveLift_endpoints Γ u)

/-- This geodesic's real metric length equals its original axis period. -/
theorem primitiveLoop_length (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (primitiveLoop Γ u).length = ENNReal.ofReal u.period := by
  let φ : unitInterval → ℝ := fun t => (t : ℝ) * u.period
  have hφ : MonotoneOn φ univ := fun s _ t _ hst =>
    mul_le_mul_of_nonneg_right hst u.period_pos.le
  have him : φ '' univ = Icc 0 u.period := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨mul_nonneg t.property.1 u.period_pos.le,
        by simpa using mul_le_mul_of_nonneg_right t.property.2 u.period_pos.le⟩
    · intro hx
      refine ⟨⟨x / u.period, div_nonneg hx.1 u.period_pos.le,
        (div_le_one u.period_pos).mpr hx.2⟩, mem_univ _, ?_⟩
      exact div_mul_cancel₀ x u.period_pos.ne'
  change eVariationOn ((OrbitSurface.projection Γ ∘ u.axis) ∘ φ) univ = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ hφ, him, primitiveAxis_eVariationOn]

/-- The original non-null/nonperipheral metric condition is proved for the
actual primitive geodesic, using the bound on all free representatives. -/
theorem primitiveLoop_positiveHomotopyLength (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (primitiveLoop Γ u).PositiveHomotopyLength :=
  ⟨u.period, u.period_pos, primitiveLoop_length_minimal Γ u⟩

/-- The quotient class length is exactly the actual ClosedLoop.length, with
the same representative used by the original PrimitiveGeometry-style fields. -/
theorem class_loop_length (c : Classes.Primitive Γ) :
    (primitiveLoop Γ (Classes.representative Γ c)).length =
      ENNReal.ofReal (Classes.length Γ c) := primitiveLoop_length Γ _

end WP.Geometry.HyperbolicModel.FreeLoops
