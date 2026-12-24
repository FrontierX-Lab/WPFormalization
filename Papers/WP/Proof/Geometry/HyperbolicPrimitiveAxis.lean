import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Papers.WP.Proof.External.HyperbolicSurfacePacking

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

open Axial Axial.Classification Axial.Uniqueness
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ))

/-- The actual SL action, viewed as actual isometries of the fixed ℍ. -/
def deckAction : Γ →* DeckIsometry where
  toFun γ := IsometryEquiv.constSMul (γ : SL(2, ℝ))
  map_one' := by
    apply IsometryEquiv.ext
    intro z
    exact one_smul (SL(2, ℝ)) z
  map_mul' γ δ := by
    apply IsometryEquiv.ext
    intro z
    exact mul_smul (γ : SL(2, ℝ)) (δ : SL(2, ℝ)) z

/-- The deck subgroup is the literal image of the original SL action. -/
def DeckGroup : Subgroup DeckIsometry := (deckAction Γ).range

variable [IsCancelSMul Γ ℍ]

theorem deckAction_injective : Function.Injective (deckAction Γ) := by
  intro γ δ h
  exact IsCancelSMul.right_cancel γ δ UpperHalfPlane.I
    (congrArg (fun e : DeckIsometry => e UpperHalfPlane.I) h)

/-- Freeness makes the original group and its actual isometry image the same
group, rather than introducing a new independent deck presentation. -/
def deckEquiv : Γ ≃* DeckGroup Γ :=
  MulEquiv.ofBijective (deckAction Γ).rangeRestrict
    ⟨fun _ _ h => deckAction_injective Γ (congrArg Subtype.val h),
      (deckAction Γ).rangeRestrict_surjective⟩

@[simp] theorem deckEquiv_apply (γ : Γ) (z : ℍ) :
    (deckEquiv Γ γ).val z = (γ : SL(2, ℝ)) • z := rfl

/-- The isometry-image presentation has exactly the original orbit fibers. -/
theorem projection_eq_iff_deck (z w : ℍ) :
    OrbitSurface.projection Γ z = OrbitSurface.projection Γ w ↔
      ∃ δ : DeckGroup Γ, δ.val z = w := by
  rw [OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨deckEquiv Γ γ, hγ⟩
  · rintro ⟨δ, hδ⟩
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    exact ⟨γ, hδ⟩

/-- A genuine instance of the original PrimitiveAxis structure for a genuine
primitive hyperbolic element; every geometric field is constructed and proved. -/
def primitiveAxis (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hprimitive : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) :
    PrimitiveAxis (DeckGroup Γ) univ where
  deck := deckEquiv Γ γ
  axis := hyperbolicAxis γ hγ
  isometry := isometry_hyperbolicAxis γ hγ
  period := translationLength γ
  period_pos := Classification.translationLength_pos γ hγ
  translates t := hyperbolicAxis_translates γ hγ t
  in_domain _ := mem_univ _
  primitive := by
    intro η m hm heq
    have h := congrArg (deckEquiv Γ).symm heq
    rw [map_pow, MulEquiv.symm_apply_apply] at h
    exact hprimitive ((deckEquiv Γ).symm η) m hm h

/-- The original period field, for any actual axis of the represented deck
element, agrees with the actual Poincaré displacement infimum. -/
theorem representedAxis_period_eq (u : PrimitiveAxis (DeckGroup Γ) univ)
    (γ : Γ) (hdeck : u.deck = deckEquiv Γ γ) :
    u.period = translationLength γ := by
  apply period_eq_translationLength γ u.axis u.isometry u.period u.period_pos
  intro t
  have h := u.translates t
  rw [hdeck, deckEquiv_apply] at h
  exact h

/-- Every original PrimitiveAxis representation of this hyperbolic deck
element has exactly the same actual trace upstairs. -/
theorem representedAxis_range_eq (u : PrimitiveAxis (DeckGroup Γ) univ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hdeck : u.deck = deckEquiv Γ γ) :
    range u.axis = range (hyperbolicAxis γ hγ) := by
  apply range_axis_eq γ hγ u.axis u.isometry u.period u.period_pos
  intro t
  have h := u.translates t
  rw [hdeck, deckEquiv_apply] at h
  exact h

/-- This equality uses the existing quotient map, not a chosen trace field. -/
theorem representedAxis_projected_trace_eq (u : PrimitiveAxis (DeckGroup Γ) univ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hdeck : u.deck = deckEquiv Γ γ) :
    OrbitSurface.projection Γ '' range u.axis =
      OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ) := by
  rw [representedAxis_range_eq Γ u γ hγ hdeck]

/-- Conjugation or inversion in the actual isometry-image subgroup pulls
back to exactly the same relation in the original SL subgroup. -/
theorem conjugateOrInverse_pullback {δ ε : DeckGroup Γ}
    (h : conjugateOrInverse δ ε) :
    ∃ c : Γ,
      (deckEquiv Γ).symm ε = c * (deckEquiv Γ).symm δ * c⁻¹ ∨
      (deckEquiv Γ).symm ε = c * ((deckEquiv Γ).symm δ)⁻¹ * c⁻¹ := by
  obtain ⟨c, h | h⟩ := h
  · refine ⟨(deckEquiv Γ).symm c, Or.inl ?_⟩
    simpa only [map_mul, map_inv] using congrArg (deckEquiv Γ).symm h
  · refine ⟨(deckEquiv Γ).symm c, Or.inr ?_⟩
    simpa only [map_mul, map_inv] using congrArg (deckEquiv Γ).symm h

/-- The original PrimitiveAxis period compatibility under the original
unoriented conjugacy relation, for the actual deck image. -/
theorem primitiveAxis_period_compatible (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hrel : conjugateOrInverse u.deck v.deck) : u.period = v.period := by
  let γ := (deckEquiv Γ).symm u.deck
  let η := (deckEquiv Γ).symm v.deck
  have hu : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hv : v.deck = deckEquiv Γ η := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  apply period_eq_of_conjugate_or_inverse γ η u.axis v.axis u.isometry v.isometry
    u.period v.period u.period_pos v.period_pos
  · intro t
    have h := u.translates t
    rw [hu, deckEquiv_apply] at h
    exact h
  · intro t
    have h := v.translates t
    rw [hv, deckEquiv_apply] at h
    exact h
  · obtain ⟨c, h | h⟩ := conjugateOrInverse_pullback Γ hrel
    · exact ⟨c, Or.inl (congrArg Subtype.val h)⟩
    · exact ⟨c, Or.inr (congrArg Subtype.val h)⟩

/-- The original PrimitiveAxis trace compatibility for hyperbolic deck
elements, projected to the same existing OrbitSurface. -/
theorem primitiveAxis_projected_trace_compatible (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (huHyperbolic : 2 < |Matrix.trace (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ)).val|)
    (hrel : conjugateOrInverse u.deck v.deck) :
    OrbitSurface.projection Γ '' range u.axis = OrbitSurface.projection Γ '' range v.axis := by
  let γ := (deckEquiv Γ).symm u.deck
  let η := (deckEquiv Γ).symm v.deck
  have hu : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hv : v.deck = deckEquiv Γ η := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  apply Axial.Uniqueness.Quotient.projected_range_eq_of_conjugate_or_inverse Γ γ η
    huHyperbolic u.axis v.axis u.isometry v.isometry u.period v.period u.period_pos v.period_pos
  · intro t
    have h := u.translates t
    rw [hu, deckEquiv_apply] at h
    exact h
  · intro t
    have h := v.translates t
    rw [hv, deckEquiv_apply] at h
    exact h
  · exact conjugateOrInverse_pullback Γ hrel

end WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
