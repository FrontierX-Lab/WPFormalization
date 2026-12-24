import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates

/-! An actual simple bordered primitive gives a simple closed curve on
the reference quotient under the very same geometric marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (SimpleTrace)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN (PeripheralSystem)

universe u v
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
  {B : BorderedGeometry.{u,v}}
  (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

/-- The reference word of a physical simple interior primitive is
represented by a simple closed reference curve. The displayed lift is
equivariant for the exact unoriented reference word read from the cap. -/
theorem primitiveReferenceWord_has_simple_reference_loop
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) :
    ∃ f : ℝ → ℍ, Continuous f ∧
      (∀ t, f (t+B.curves.length γ) = (primitiveReferenceWord ρ C γ : PSL2) • f t) ∧
      InjOn (projection R.val ∘ f) (Ico 0 (B.curves.length γ)) := by
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let w := primitiveReferenceWord ρ C γ
  let e := markedReferenceDeckEquiv ρ
  have hWord : ρ.val.hom w = (a.deck : PSL2) :=
    congrArg Subtype.val (e.apply_symm_apply a.deck)
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hPeriod := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hPeriod
  obtain ⟨E,_,hE⟩ := ρ.property.marking
  let f := E.symm ∘ a.axis
  refine ⟨f,E.symm.continuous.comp a.isometry.continuous,?_,?_⟩
  · intro t
    apply E.injective
    change E (E.symm (a.axis (t+B.curves.length γ))) = E ((w : PSL2) • E.symm (a.axis t))
    rw [hE,E.apply_symm_apply,E.apply_symm_apply,hWord,hPeriod,a.translates]
  · intro s hs' t ht' hEq
    have hp : projection R.val (f s) = projection R.val (f t) := hEq
    obtain ⟨d,hd⟩ := (projection_eq_iff R.val _ _).mp hp
    have hAct : ρ.val.hom d • a.axis s = a.axis t := by
      have h := congrArg E hd
      change E ((d : PSL2) • E.symm (a.axis s)) = E (E.symm (a.axis t)) at h
      simpa only [hE,E.apply_symm_apply] using h
    have hPr : projection Γ (a.axis s) = projection Γ (a.axis t) :=
      (projection_eq_iff Γ _ _).mpr ⟨e d,hAct⟩
    exact ((CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs) hs' ht'
      (Subtype.ext hPr)

end WP.V5.Local.BorderedSource
