import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedCurveConjugacy

/-! Both inherited cuffs and reference words use the same conjugator on the actual parent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LiteralCutTransplant
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.IntrinsicLift WP.V5.Local.BorderedSource

universe u v
variable {B : BorderedGeometry.{u, v}} (hc : B.surface.domain = univ)
    (Q : IntrinsicPiece B) (a : PSL2) (hi : (interior Q.model.surface.domain).Nonempty)
    (hp : ∀ z ∈ Q.model.surface.domain,
      Q.point (Q.model.surface.project z) = B.surface.project (a • z))

include hc hi hp in
theorem placed_primitive_deck_class (γ : Q.model.curves.Primitive) (p : PSL2)
    (h : SameBoundaryDeckClass Q.model.surface (Q.model.curves.representative γ).deck.val p) :
    SameBoundaryDeckClass B.surface
      (B.curves.representative (Q.primitiveProjection γ)).deck.val (a * p * a⁻¹) := by
  obtain ⟨e,he⟩ := h
  let f : B.surface.Γ := ⟨_,placed_deck_mem hc Q a hi hp e⟩
  obtain ⟨d,hd⟩ := placed_curve_deck_conjugacy hc Q a hi hp γ
  refine ⟨d*f,?_⟩
  simp only [Subgroup.coe_mul,f,map_mul,map_inv]
  rcases hd with hd | hd <;> rcases he with he | he
  · left; rw [hd,he]; group
  · right; rw [hd,he,map_inv]; group
  · right; rw [hd,he]; group
  · left; rw [hd,he,map_inv]; group

open WP.V5.Local.BasedCarrier
open WP.V5.Local.FN (PeripheralSystem)

theorem reference_word_deck_representative
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ)) (γ : B.curves.Primitive) :
    (B.curves.representative γ).deck.val = pslToIsometryHom
      (C.coordinate * ρ.val.hom (primitiveReferenceWord ρ C γ) * C.coordinate⁻¹) := by
  let x := C.markedAxisEquiv.symm (B.curves.representative γ)
  let e := markedReferenceDeckEquiv ρ
  have he : ρ.val.hom (primitiveReferenceWord ρ C γ) = (x.deck : PSL2) :=
    congrArg Subtype.val (e.apply_symm_apply x.deck)
  rw [he]
  exact congrArg (fun t => t.deck.val) (C.markedAxisEquiv.apply_symm_apply _).symm

end WP.V5.Stage1.LiteralCutTransplant
