import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginMarkedShapeTraces

/-! The exact same-labelled-source conjugacy identifies the marked axial
sample with an original physical route on the labelled quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.Geometry.HyperbolicModel

namespace WP.V5.Brownian.BC

/-- The actual labelled source replay gives the same original fixed word
trace after the literal conjugacy of the source marking. -/
theorem actual_origin_labelled_source_axial_word_trace_from_shape
    {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
    (ρ : MarkedRepresentation P) {Δ : SurfaceGroup}
    (C : LabelledCuspGeometry Δ n) (j : Fin n)
    (hSource : IsSameLabelledSource P ρ Δ C.peripheral)
    (e : ActualOriginShapeParameterIndex C j ≃ Fin k)
    (hf : let _ := C.discrete
          let _ := C.free
          OrbitSurface.area C.lift.group univ ≠ ⊤)
    (d : Deck R.val) (hAx : IsAxial (ρ.val.hom d)) :
    let x := actualOriginShapeCoordinates C j e
    ∃ W : ActualOriginIntrinsicRouteCode k,
      x ∈ actualOriginShapeFNTraceDomain W ∧
      actualOriginIntrinsicCuffLength W x = physicalLength (ρ.val.hom d) ∧
      actualOriginIntrinsicAbsoluteTrace W x = 2 * Real.cosh (physicalLength (ρ.val.hom d)/2) := by
  obtain ⟨h,hDeck,_⟩ := hSource
  let d' := h⁻¹ * ρ.val.hom d * h
  have hd' : d' ∈ Deck Δ := by
    apply (hDeck d').mpr
    have he : h*d'*h⁻¹ = ρ.val.hom d := by dsimp only [d']; group
    rw [he]
    exact ⟨d,rfl⟩
  let z : Deck Δ := ⟨d',hd'⟩
  let g := C.lift.equivalence.symm z
  have hG : (QuotientGroup.mk g.val : PSL2) = d' := by
    rw [C.lift.projects]
    exact congrArg Subtype.val (C.lift.equivalence.apply_symm_apply z)
  have hZ : IsAxial d' := by
    obtain ⟨a,hIso,L,hL,hP⟩ := hAx
    let b (t : ℝ) := h⁻¹ • a t
    refine ⟨b,(isometry_smul ℍ h⁻¹).comp hIso,L,hL,?_⟩
    intro t
    change d' • (h⁻¹ • a t) = h⁻¹ • a (t+L)
    rw [←mul_smul,show d'*h⁻¹ = h⁻¹*ρ.val.hom d by dsimp only [d']; group,mul_smul,hP]
  have hLen : physicalLength d' = physicalLength (ρ.val.hom d) := by
    change physicalLength (h⁻¹ * ρ.val.hom d * h) = _
    simpa only [inv_inv] using physicalLength_conjugate (ρ.val.hom d) h⁻¹
  have hr := actual_origin_axial_deck_trace_from_actual_shape C j e hf g (hG.symm ▸ hZ)
  rw [hG,hLen] at hr
  exact hr

end WP.V5.Brownian.BC
