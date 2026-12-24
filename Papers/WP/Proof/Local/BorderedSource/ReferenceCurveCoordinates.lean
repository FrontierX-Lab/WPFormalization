import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates

/-! The primitive axis of an original bordered curve determines its
literal primitive word in the common reference marking group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN (IsPrimitiveDeck PeripheralSystem physicalLength)

universe u v

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)

/-- The marking identifies the reference deck with the same holonomy
group by the actual faithful representation. -/
def markedReferenceDeckEquiv : Deck R.val ≃* Deck (BorderedWP.markedImage ρ) :=
  MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr ρ.property.faithful,
      MonoidHom.rangeRestrict_surjective _⟩

variable {B : BorderedGeometry.{u,v}}
  (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

/-- A representative of the unoriented primitive word. A different axial
representative changes the word by conjugating and possibly inverting it. -/
def primitiveReferenceWord (γ : B.curves.Primitive) : Deck R.val :=
  (markedReferenceDeckEquiv ρ).symm
    (C.markedAxisEquiv.symm (B.curves.representative γ)).deck

/-- The native curve is encoded by a truly primitive reference word and
its physical geodesic length is the same holonomy displacement length. -/
theorem primitiveReferenceWord_length (γ : B.curves.Primitive) :
    IsPrimitiveDeck R.val (primitiveReferenceWord ρ C γ) ∧
      B.curves.length γ = physicalLength (ρ.val.hom (primitiveReferenceWord ρ C γ)) := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let e := markedReferenceDeckEquiv ρ
  have hWord : e (primitiveReferenceWord ρ C γ) = a.deck := e.apply_symm_apply a.deck
  have hAxis : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    apply axial_ne_one hAxis
    have h1 := congrArg e h
    rw [hWord,map_one] at h1
    exact congrArg Subtype.val h1
  · intro b m hm h
    apply a.primitive (e b) m hm
    have h' := congrArg e h
    rwa [map_pow,hWord] at h'
  · have hγ : B.curves.classOf (C.markedAxisEquiv a) = γ :=
      (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
        (B.curves.class_representative γ)
    have h := (C.marked_axis_class_length_trace B.curves a).1
    rw [hγ] at h
    change _ = physicalLength ((e (primitiveReferenceWord ρ C γ) : Deck _) : PSL2)
    rw [hWord,h]
    exact psl_period_eq_translationLength _ a.axis a.isometry a.period a.period_pos a.translates

/-- The native count uses one class per actual reference conjugacy class
up to reversal. This is the equivalence relation of the curve-orbit cover. -/
theorem primitiveReferenceWord_class_eq_iff (γ η : B.curves.Primitive) :
    γ = η ↔ pslConjugateOrInverse (primitiveReferenceWord ρ C γ) (primitiveReferenceWord ρ C η) := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let b := C.markedAxisEquiv.symm (B.curves.representative η)
  let e := markedReferenceDeckEquiv ρ
  have hClass (q : B.curves.Primitive) :
      B.curves.classOf (C.markedAxisEquiv (C.markedAxisEquiv.symm (B.curves.representative q))) = q :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative q)
  have h := C.marked_axis_class_eq_iff B.curves a b
  change (_ = _) ↔ pslConjugateOrInverse (e.symm a.deck) (e.symm b.deck)
  exact
    (show γ = η ↔ pslConjugateOrInverse a.deck b.deck from by
      simpa only [a,b,hClass] using h).trans (by
      constructor
      · rintro ⟨g,hg | hg⟩
        · exact ⟨e.symm g,Or.inl (by simpa only [map_mul,map_inv] using congrArg e.symm hg)⟩
        · exact ⟨e.symm g,Or.inr (by simpa only [map_mul,map_inv] using congrArg e.symm hg)⟩
      · rintro ⟨g,hg | hg⟩
        · exact ⟨e g,Or.inl (by
            simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg e hg)⟩
        · exact ⟨e g,Or.inr (by
            simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg e hg)⟩)

end WP.V5.Local.BorderedSource
