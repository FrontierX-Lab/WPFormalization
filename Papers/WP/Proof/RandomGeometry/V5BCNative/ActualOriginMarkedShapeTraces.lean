import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeDeckReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeFNReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCenteredCuspedFN

/-! The intrinsic absolute traces read the exact original marked
holonomies, including their orientable physical cuff lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.Statements
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
  (ρ : MarkedRepresentation P) (S : LabelledCuspGeometry (FN.markedImage ρ) n) (i : Fin n)

/-- The exact SL lift of a word on the original marked representation. -/
def actualOriginMarkedDeckWord (d : Deck R.val) : S.lift.group :=
  S.lift.equivalence.symm ⟨ρ.val.hom d,⟨d,rfl⟩⟩

/-- This SL word represents the literal marked PSL holonomy. -/
theorem actual_origin_marked_deck_word_projects (d : Deck R.val) :
    (QuotientGroup.mk (actualOriginMarkedDeckWord ρ S d).val : PSL2) = ρ.val.hom d := by
  rw [S.lift.projects]
  exact congrArg Subtype.val (S.lift.equivalence.apply_symm_apply ⟨ρ.val.hom d,⟨d,rfl⟩⟩)

/-- Every actual axial deck word is represented by an intrinsic countable
physical route on the exact original relative coordinate vector. -/
theorem actual_origin_axial_deck_trace_from_actual_shape
    {Δ : SurfaceGroup} (C : LabelledCuspGeometry Δ n) (j : Fin n)
    (e : ActualOriginShapeParameterIndex C j ≃ Fin k)
    (hf : let _ := C.discrete
          let _ := C.free
          OrbitSurface.area C.lift.group univ ≠ ⊤)
    (g : C.lift.group) (hAx : IsAxial (QuotientGroup.mk g.val : PSL2)) :
    let x := actualOriginShapeCoordinates C j e
    ∃ W : ActualOriginIntrinsicRouteCode k,
      x ∈ actualOriginShapeFNTraceDomain W ∧
      actualOriginIntrinsicCuffLength W x = physicalLength (QuotientGroup.mk g.val : PSL2) ∧
      actualOriginIntrinsicAbsoluteTrace W x =
        2 * Real.cosh (physicalLength (QuotientGroup.mk g.val : PSL2)/2) := by
  intro x
  let G := (g : SL(2, ℝ))
  have hg := (isAxial_mk_iff G).mp hAx
  obtain ⟨Q,hQ⟩ := actual_origin_deck_holonomy_from_actual_shape C j e hf
  obtain ⟨W,hW,hGW⟩ := hQ g
  let A := actualOriginIntrinsicRoute W x
  have hTr : |Matrix.trace G.val| = actualOriginIntrinsicAbsoluteTrace W x := by
    change |Matrix.trace G.val| = |Matrix.trace A.val|
    rcases hGW with h | h
    · change G = Q*A*Q⁻¹ at h
      rw [h,trace_conjugate]
    · change G = -(Q*A*Q⁻¹) at h
      rw [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg,trace_conjugate]
  have hPos : x ∈ actualOriginShapeFNTraceDomain W := ⟨hW,hTr ▸ hg⟩
  have hLen : physicalLength (QuotientGroup.mk g.val : PSL2) = actualOriginIntrinsicCuffLength W x := by
    change translationLength G = 2 * Real.arcosh (actualOriginIntrinsicAbsoluteTrace W x/2)
    rw [translationLength_eq_arcosh G hg,hTr]
  refine ⟨W,hPos,hLen.symm,?_⟩
  rw [hLen,actualOriginIntrinsicCuffLength,show ∀ y : ℝ, 2*y/2 = y by intro y; ring,
    Real.cosh_arcosh (by linarith only [hPos.2])]
  ring

/-- Every fixed original axial marked word is represented by an intrinsic
countable physical route on its exact relative coordinate vector. -/
theorem actual_origin_marked_axial_word_trace_from_actual_shape
    (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (d : Deck R.val) (hAx : IsAxial (ρ.val.hom d)) :
    let x := actualOriginShapeCoordinates S i e
    ∃ W : ActualOriginIntrinsicRouteCode k,
      x ∈ actualOriginShapeFNTraceDomain W ∧
      actualOriginIntrinsicCuffLength W x = physicalLength (ρ.val.hom d) ∧
      actualOriginIntrinsicAbsoluteTrace W x = 2 * Real.cosh (physicalLength (ρ.val.hom d)/2) := by
  let g := actualOriginMarkedDeckWord ρ S d
  have h := actual_origin_marked_deck_word_projects ρ S d
  have hAx' : IsAxial (QuotientGroup.mk g.val : PSL2) := h.symm ▸ hAx
  have hr := actual_origin_axial_deck_trace_from_actual_shape S i e hf g hAx'
  change (QuotientGroup.mk g.val : PSL2) = ρ.val.hom d at h
  rw [h] at hr
  exact hr

end WP.V5.Brownian.BC
